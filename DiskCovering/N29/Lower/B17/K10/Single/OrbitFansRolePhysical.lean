module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleBounds
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGate
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansFares
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleBounds
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGate
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansFares

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)
open DiskCovering.Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanArcs Fan.B17Unit22.FanFine Fan.B17Unit22.FanLedger
open DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.Classification.OriginalArea Bridge.Classification.SeventeenBridgeCorner
open scoped BigOperators

set_option maxRecDepth 500 in
theorem refine_bin (i:Bin) {u:ℝ} (fits:Contains (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.owner i) u):
    ∃ a:Fin 128,parent a=i ∧ Contains (Fan.B17Unit22.FanArcs.window a) u:=by
  have endpoints:∀ k:Bin,ownerGrid 128 (2*k.val)=ownerGrid 64 k.val ∧
        ownerGrid 128 (2*k.val+2)=ownerGrid 64 (k.val+1):=by native_decide
  let f:=fun j:Nat=>(ownerGrid 128 (2*i.val+j):ℝ)
  have lower : f 0≤u := by
    change (ownerGrid 128 (2*i.val+0):ℝ)≤u
    rw [Nat.add_zero,(endpoints i).1]
    exact fits.1
  have upper : u≤f (1+1) := by
    change u≤(ownerGrid 128 (2*i.val+2):ℝ)
    rw [(endpoints i).2]
    exact fits.2
  obtain ⟨j,lo,hi⟩:=Fan.B17Unit22.FanProduct.bin f u (n:=1) lower upper
  let a : Fin 128 := ⟨2*i.val+j.val,by omega⟩
  have par : parent a=i := by
    apply Fin.ext
    change (2*i.val+j.val)/2=i.val
    omega
  refine ⟨a,par,lo,?_⟩
  change u≤(ownerGrid 128 (2*i.val+j.val+1):ℝ)
  simpa only [f,Nat.add_assoc] using hi

attribute [local irreducible] slice Fan.B17Unit22.FanFine.limit fee dead in
private theorem fee_of_live_row (j : Bool) (a b : Fin 128) (k : Nat)
    (cost : Fin 4 → ℤ) (rows : rowOK j a b cost = true)
    (mem : k ∈ List.range (width (limit j a b)))
    (live : dead (slice a b (limit j a b) k) j = false) (r : Fin 4) :
    cost r ≤ fee (slice a b (limit j a b) k) j r := by
  unfold rowOK at rows
  have checked := List.all_eq_true.mp rows k mem
  dsimp only at checked
  simp only [live, Bool.false_or] at checked
  exact of_decide_eq_true checked r

private theorem selected_corner_payment (r : Fin 4) (u l h bound : ℝ)
    (a : u + (if (number r).val=0 then 0 else (1/5:ℝ)*l) +
      (if (number r).val=2 then (1/5:ℝ)*h else 0) ≤ bound)
    (b : u + (if (number r).val=0 then 0 else (1/5:ℝ)*h) +
      (if (number r).val=2 then (1/5:ℝ)*l else 0) ≤ bound) :
    u + ((if left r then l else 0) + (if right r then h else 0))/5 ≤ bound := by
  fin_cases r <;> norm_num [number,left,right] at a b ⊢ <;> linarith only [a,b]

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

def corrected (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T:Orientation D.labels) (i:Owner) (r:Fin 4):ℝ:=
  let v:=corners D hb E i
  net E T i-((if left r then v.1 else 0)+(if right r then v.2 else 0))/5

private theorem triangle_payment (q : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Line) (mem : q ∈ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.lines)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f, 0 < tripleArea d (T.val f))
    {a b s : Fin n} (f : Finset (Fin n)) (actual : f ∈ D.labels.1)
    (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b) (ids : f = {s,a,b}) (v : Fin 4)
    (tag : q.count = (number v).val) :
    area T d f + (9/20)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f s +
      ((if left v then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f a else 0) +
        (if right v then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f b else 0))/5 ≤
      (q.cap:ℝ) + (q.slope:ℝ)*sqDist (p d a) (p d b) := by
  have p1 := true_line q mem M cap T pos f actual sa sb ab ids
  have p2 := true_line q mem M cap T pos f actual sb sa ab.symm
    (by rw [ids]; simp [Finset.pair_comm])
  rw [sqDist_swap (p d b) (p d a)] at p2
  apply selected_corner_payment v
  · simpa only [tag] using p1
  · simpa only [tag] using p2

attribute [local irreducible] line fees dead credit roof slice Fan.B17Unit22.FanFine.limit fee in
set_option maxRecDepth 500 in
theorem actual (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Chart D Q hb cv) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (x:Owner→Bin) (fit:∀k,Contains (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.owner (x k)) (realRadius D hb k)) (i:Owner)
    (live:i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) (r₀:Fin 4):
    let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
    (fees (decide (i∈origins D hb)) r₀ (x i) (x j):ℝ)≤(unit:ℝ)*corrected C.ears T i r₀:=by
  let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i;let o:=ownerAt D hb;let z:=C.ears.w i;let f:=K11.Classification.SeventeenEleven.Ear.Many.face C.ears i
  let X:=scaled d (o i);let Y:=scaled d (o j);let Z:=scaled d z
  let J:=decide (i∈origins D hb)
  obtain ⟨a,aa,la⟩:=refine_bin (x i) (fit i)
  obtain ⟨b,bb,lb⟩:=refine_bin (x j) (fit j)
  obtain ⟨k,km,dom,diam,cr,F,φ⟩:=original_slab M coarse cap C T i live a b la lb
  let t:=slice a b (limit J a b) k
  have P:Domain t X Y:=dom
  have md:dead t J=false ∧ _:=funded P J diam cr (fun h=>F (by simpa [J] using h)) r₀
  have lower:(fees J r₀ (x i) (x j):ℝ)≤(fee t J r₀:ℝ):=by
    have cost : fees J r₀ (parent a) (parent b) ≤ fee t J r₀ :=
      fee_of_live_row J a b k (fun v => fees J v (parent a) (parent b)) (on_rows J a b) km md.1 r₀
    rw [←aa,←bb]
    exact (Int.cast_le (R := ℝ)).mpr cost
  have face:f={z,o i,o j}:=by simp [f,z,o,j,K11.Classification.SeventeenEleven.Ear.Many.face,K11.Classification.SeventeenEleven.Ear.Many.ends]
  have actual:f∈D.labels.1:=C.ears.actual i live
  have distinct:i≠j:=by
    by_cases e:i∈origins D hb <;> simp only [j,K11.Classification.SeventeenEleven.Ear.Many.next,e,ite_true,ite_false] <;>
       first | exact (by decide:∀ k:Owner,k≠tip k) i | exact (by decide:∀ k:Owner,k≠nextOwner (tip k)) i
  have xy:o i≠o j:=(rim17 D hb).1.ne distinct
  have own (k:Owner):o k∈positiveOwners d:=by
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have diff (k:Owner):z≠o k:=by
    intro eq
    apply C.ears.non i live
    change z∈positiveOwners d
    rw [eq]
    exact own k
  have hit (k:Fin n) (h:k=z ∨ k=o i ∨ k=o j):k∈f:=by rw [face];simpa using h
  let A:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  let L:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (o i);let R:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (o j)
  have lc:corner X Y Z=L:=B15.Classification.AnnularPrice.Cluster.angle_original M actual (hit _ (by simp)) (hit _ (by simp))
        (hit _ (by simp)) xy (diff _).symm (diff _).symm
  have rc:corner Y Z X=R:=B15.Classification.AnnularPrice.Cluster.angle_original M actual (hit _ (by simp)) (hit _ (by simp))
        (hit _ (by simp)) (diff _).symm xy.symm (diff _)
  have pay := triangle_payment (line (number r₀) (zid t)) (line_mem (number r₀) (zid t))
    M cap T pos f actual (diff i) (diff j) xy face r₀ (tags (number r₀) (zid t))
  have dist : sqDist (p d (o i)) (p d (o j)) = sqDist X Y := rfl
  rw [dist] at pay
  have B:= (boxes P).cost;have roof:=chord_roof P diam r₀
  have whole:=md.2
  have sector:wedge d (o i) (o j)=length X*length Y*Real.sin (Geometry.Basic.SignedAngle.value X Y)/2:=by
    exact congrArg (fun y:ℝ=>y/2) (Geometry.Basic.SignedAngle.cross_value X Y)
  let O:Point:=(0,0)
  change (credit t J r₀:ℝ)≤(unit:ℝ)*((if left r₀ then corner X Y O else 0)+(if right r₀ then corner Y O X else 0))/5 at whole
  have U:(0:ℝ)≤unit:=by norm_num [unit]
  have tax:=(mul_le_mul_of_nonneg_left pay U).trans roof
  unfold fee at lower
  push_cast at lower
  change (fees J r₀ (x i) (x j):ℝ)≤(unit:ℝ)*corrected C.ears T i r₀
  dsimp only [corrected,corners,before,after,net]
  change _≤(unit:ℝ)*(wedge d (o i) (o j)-area T d f-(463/50)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-(9/20)*A-
    ((if left r₀ then corner X Y Z-corner X Y O else 0)+(if right r₀ then corner Y Z X-corner Y O X else 0))/5)
  rw [sector,←φ,lc,rc]
  dsimp only [Fan.B17Unit22.FanLedger.price,Fan.B17Unit22.FanLedger.eta] at B
  cases l:left r₀ <;> cases h:right r₀ <;> simp only [l,h,Bool.false_eq_true,↓reduceIte] at whole tax ⊢ <;>
    push_cast at B <;> nlinarith only [B,tax,whole,lower]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
