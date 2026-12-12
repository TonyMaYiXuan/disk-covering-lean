module

public import DiskCovering.N29.Lower.B17.K10.DeepRimGeometry
meta import DiskCovering.N29.Lower.B17.K10.DeepRimGeometry
public import DiskCovering.N29.Lower.B17.Fan.ChordBank
meta import DiskCovering.N29.Lower.B17.Fan.ChordBank
public import DiskCovering.N29.Lower.B17.K10.DeepRimPhysical
meta import DiskCovering.N29.Lower.B17.K10.DeepRimPhysical
public import DiskCovering.N29.Lower.B17.Fan.SharpProbe
meta import DiskCovering.N29.Lower.B17.Fan.SharpProbe

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanChord Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open Exact.Interval Geometry.Circle.HarmonicCapTree
open scoped Classical
def slope : ℚ:=926/100
def limit (jump : Bool) : ℚ:=if jump then 187/50 else 2317/1000
def floorValue (b : Bounds) := b.lo*(1+rootLo (1-b.hi^2))
def high (b : Bounds) := (Finset.Icc (sqSlot (4*b.lo^2)) (sqSlot (4*b.hi^2))).sup top
def ceiling (b : Bounds) : ℚ:=(high b:ℚ)/unit
def testLeaf (j : Bool) (b : Bounds) := decide (0≤b.lo ∧ b.hi≤1 ∧ 0≤rootLo (1-b.hi^2) ∧
    (rootLo (1-b.hi^2))^2≤1-b.hi^2) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test slope (limit j-ceiling b+floorValue b) j b

def check (j : Bool) (b : Bounds) : Nat→Bool
  | 0=>testLeaf j b
  | n+1=> testLeaf j b || (check j (leftHalf b) n && check j (rightHalf b) n)

noncomputable section
theorem capped {j : Bool} {b : Bounds} {h m x A B : ℝ} (E : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge j h m x A)
    (span : Contains b h) (price : (unit:ℝ)*B≤(top (physSlot (4*h^2)):ℝ)) (ok : testLeaf j b=true) :
    (slope:ℝ)*Real.arctan x-(m^2-h^2)*x/2+B<(limit j:ℝ) := by
  obtain ⟨base,test⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨lo,hi,rp,rs⟩:=of_decide_eq_true base
  have l : 0≤(b.lo:ℝ):=by exact_mod_cast lo
  have u : (b.hi:ℝ)≤1:=by exact_mod_cast hi
  have nn : 0≤(b.hi:ℝ):=E.h0.trans span.2
  have rpos : 0≤(rootLo (1-b.hi^2):ℝ):=by exact_mod_cast rp
  have rlo : (rootLo (1-b.hi^2):ℝ)≤Real.sqrt (1-h^2) := by
    apply (sq_le_sq₀ rpos (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith only [pow_le_pow_left₀ E.h0 E.h1 2] : 0≤1-h^2)]
    have sub : (rootLo (1-b.hi^2):ℝ)^2≤1-(b.hi:ℝ)^2:=by exact_mod_cast rs
    linarith only [sub,pow_le_pow_left₀ E.h0 span.2 2]
  have floor : (floorValue b:ℝ)≤h*(1+Real.sqrt (1-h^2)) := by
    rw [floorValue,Rat.cast_mul,Rat.cast_add,Rat.cast_one]
    apply mul_le_mul span.1 (add_le_add_right rlo 1) _ E.h0
    linarith only [rpos]
  have inc (s : ℚ) : physSlot (4*(s:ℝ)^2)=sqSlot (4*s^2) := by
    have cast : ((4*s^2:ℚ):ℝ)=4*(s:ℝ)^2 := by push_cast;rfl
    rw [←cast]
    exact slot_cast (4*s^2)
  have range : physSlot (4*h^2)∈Finset.Icc (sqSlot (4*b.lo^2)) (sqSlot (4*b.hi^2)):=by
    rw [Finset.mem_Icc,←inc,←inc];exact ⟨monotone_slot (by nlinarith only [pow_le_pow_left₀ l span.1 2]),
      monotone_slot (by nlinarith only [pow_le_pow_left₀ E.h0 span.2 2])⟩
  have ib : top (physSlot (4*h^2))≤high b:=Finset.le_sup (f:=top) range
  have charge : B≤(ceiling b:ℝ) := by
    change B≤↑((high b:ℚ)/(unit:ℚ));push_cast
    apply (le_div_iff₀ (by norm_num [unit])).mpr
    exact (mul_comm _ _).trans_le (price.trans (by exact_mod_cast ib))
  have reduced : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge j h m x (floorValue b:ℝ):=⟨E.h0,E.h1,E.m0,E.x0,E.angle,E.lens,floor⟩
  have now:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test_sound reduced span test
  push_cast at now
  linarith only [now,charge]

theorem sound {j : Bool} {b : Bounds} {h m x A B : ℝ} (E : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge j h m x A)
    (span : Contains b h) (price : (unit:ℝ)*B≤(top (physSlot (4*h^2)):ℝ)) {n : Nat} (run : check j b n=true) :
    (slope:ℝ)*Real.arctan x-(m^2-h^2)*x/2+B<(limit j:ℝ) := by
  induction n generalizing b with
  | zero=>exact capped E span price run
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp run with y|z
    · exact capped E span price y
    · obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp z
      rcases midpoint_cases span with l|r
      · exact ih l a
      · exact ih r c

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanPort Fan.B17Unit22.FanProduct Fan.B17Unit22.FanLedger Fan.B17Unit22.FanCoarse Fan.B17Unit22.FanScalar
open Fan.B17Unit22.FanSample DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter B17Unit22.SwitchMatrix B17Unit22.TipChain B17Unit22.TipArea Exact.Interval

def seamScore : Coeff:=⟨0,eta,1⟩

theorem apex_cap {R β : ℝ} (rr : R∈Set.Icc (0:ℝ) 1) (span : β∈Set.Icc (0:ℝ) Real.pi) :
    R^2*(Real.sin (2*β)/2+Real.sin β)-(eta:ℝ)*β≤7/8 := by
  have chans : ∀ i : Fin 64, (gridBand i).ok ∧ priceAt samples seamScore (gridBand i) 0≤7/8 := by native_decide
  let T := β/Real.pi
  have end0 : ((0:Nat):ℝ)/64≤T := by simpa [T] using div_nonneg span.1 Real.pi_pos.le
  have end1 : T≤((63+1:Nat):ℝ)/64 := by norm_num;exact (div_le_one Real.pi_pos).mpr span.2
  obtain ⟨i,lo,hi⟩ := Fan.B17Unit22.FanProduct.bin (fun k : Nat => (k:ℝ)/64) T (n:=63) end0 end1
  have fd := (chans i).1
  have sub : (gridBand i).has T := by
    constructor
    · simpa [gridBand] using lo
    · simpa [gridBand] using hi
  have q := priced trig_checked (q:=seamScore) fd sub 0
  have peak : (priceAt samples seamScore (gridBand i) 0:ℝ)≤7/8 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 (chans i).2
  have mult : Real.pi*T=β := by dsimp [T];field_simp
  rw [mult] at q
  norm_num [seamScore,val] at q
  change Real.sin (2*β)/2+Real.sin β≤(priceAt samples seamScore (gridBand i) 0:ℝ)+(eta:ℝ)*β at q
  have area : 0≤Real.sin (2*β)/2+Real.sin β := by
    rw [Real.sin_two_mul]
    have c : 0≤1+Real.cos β := by linarith only [Real.neg_one_le_cos β]
    nlinarith only [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi span.1 span.2) c]
  have square := (sq_le_sq₀ rr.1 (by norm_num : (0:ℝ)≤1)).mpr rr.2
  nlinarith only [q,peak,mul_le_mul_of_nonneg_right square area]

theorem endpoint_cap {s u g : ℝ} (sl : (151125/100000:ℝ)≤s) (sh : s≤441631/100000)
    (ul : (351125/100000:ℝ)≤u) (uh : u≤441631/100000) (H : EndpointDomain s u g) : |g|≤366511/100000 := by
  have tab : ∀ i : Fin 256,∀ j : Fin 32,half i j≤36651100:=by native_decide
  obtain ⟨i,lo,hi⟩:=Fan.B17Unit22.FanProduct.bin (fun k => (shellGrid 256 k:ℝ)) s (n:=255)
    (by norm_num [shellGrid,grid,unit];linarith only [sl]) (by norm_num [shellGrid,grid,unit];linarith only [sh])
  obtain ⟨j,l,h⟩:=Fan.B17Unit22.FanProduct.bin (fun k => (ownerGrid 32 k:ℝ)) u (n:=31)
    (by norm_num [ownerGrid,grid,unit];linarith only [ul]) (by norm_num [ownerGrid,grid,unit];exact uh)
  have price:=endpoint_price i j sh (by linarith only [sl]) (by linarith only [ul]) ⟨lo,hi⟩ ⟨l,h⟩ H
  have upper : (half i j:ℝ)≤36651100:=by exact_mod_cast tab i j
  norm_num [unit] at price
  linarith only [price,upper]

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
def depth : Vector Nat 2 := #v[10,11]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross length length_nonneg vsub)
open Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open Fan.B17Unit22.FanProduct Fan.B17Unit22.FanLedger Fan.B17Unit22.FanChord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

theorem checked : check false ⟨0,1⟩ (depth.get 0)=true ∧ check true ⟨0,1⟩ (depth.get 1)=true:=by native_decide

def debit (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (T : Orientation D.labels) (i : Slot) :=
  let f:=K11.Classification.SeventeenEleven.Ear.Many.face E i;let o:=ownerAt D hb
  Bridge.Classification.SeventeenBridgeCorner.wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-area T d f-
    (slope:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-(eta:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (E.w i)

theorem actual_step (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    -(limit (decide (i∈origins D hb)):ℝ)<debit D hb E T i := by
  let s:=origins D hb;let o:=ownerAt D hb;let Z:=fun i : Slot=>scaled d (o i)
  let v:=K11.Classification.SeventeenEleven.Ear.Many.next s i;let f:=K11.Classification.SeventeenEleven.Ear.Many.face E i;let g:=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  have data:=owner_radii D hb M coarse cap
  have radi (i : Slot) : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length (Z i) := by
    simpa [Z,o,ownerRange,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using (data i).1
  have large (i : Slot) : 1<length (Z i) := by linarith only [radius_large data i]
  have genu : ({E.w i,o i,o v}:Finset (Fin n))∈D.labels.1 := by simpa [o,v,s,K11.Classification.SeventeenEleven.Ear.Many.ends] using E.actual i live
  have face : f={E.w i,o i,o v} := by simp [f,K11.Classification.SeventeenEleven.Ear.Many.face,o,v,s,K11.Classification.SeventeenEleven.Ear.Many.ends]
  have diff : i≠v := by by_cases k : i∈s <;> simp only [v,K11.Classification.SeventeenEleven.Ear.Many.next,k,ite_true,ite_false] <;>
    first | exact (by decide : ∀ i : Slot,i≠tip i) i | exact (by decide : ∀ i : Slot,i≠nextOwner (tip i)) i
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have ix (j : Slot) : E.w i≠o j := fun id=>E.non i live (id.symm ▸ own j)
  obtain ⟨R,dpos,r0,r1,angle,side,areaBound⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos (ix i) (ix v) ((rim17 D hb).1.ne diff) genu
  let h:=edgeLength (Z i) (Z v)/2
  let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d ({E.w i,o i,o v}:Finset (Fin n)) (E.w i)
  have half : h=R*Real.sin θ := by change length (vsub (p d (o i)) (p d (o v)))/2=_;linarith only [side]
  obtain ⟨h0,h1,ar⟩:=side_area r0 r1 ⟨angle.1.le,angle.2.le⟩ half areaBound
  have raw : Geometry.Basic.SignedAngle.value (Z i) (Z v)=g := by
    by_cases ear : i∈s
    · simpa [Z,o,g,v,s,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,ear,tip,nextOwner,show i+1+1=i+2 by abel] using
        (DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.skip data M cap ear).1
    · simpa [Z,o,g,v,s,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,ear,tip] using (owner_step_of_large D M cap hb large i).2.1
  have gp : 0≤g := by
    dsimp [g,K11.Classification.SeventeenEleven.Ear.Many.advance];split <;> first
      | exact add_nonneg (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).1
      | rw [add_zero]
        change 0≤Geometry.Basic.VectorAngle.angle _ _
        exact (angle_mem_Icc _ _).1
  have fangle : Geometry.Basic.VectorAngle.angle (Z i) (Z v)=g := by
    rw [←Geometry.Basic.SignedAngle.abs_value,raw,abs_of_nonneg gp]
  have cr : 0≤cross (Z i) (Z v) := by
    rw [Geometry.Basic.SignedAngle.cross_value,raw,←fangle]
    exact mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2)
  have common : decide (i∈s)=false → ∃ w,length w=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) ∧ sqDist w (Z i)≤1 ∧ sqDist w (Z v)≤1 := by
    intro hj
    have hi : i∉s := by simpa using hj
    simpa only [v,K11.Classification.SeventeenEleven.Ear.Many.next,hi,ite_false,Z,o,show ((B18.Classification.Eighteen.Chord.q:ℚ):ℝ)=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) by norm_num [B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]] using handover D hb M cap i
  let j:=decide (i∈s)
  obtain ⟨m,x,law,turn,line⟩:=exact_coordinates j (Z i) (Z v) (area T d f) ⟨radi i,radi v⟩ common cr h0 h1 (by simpa only [face] using ar)
  obtain ⟨b,mem,bound⟩:=transfer dpos ⟨r0,r1⟩ angle side
  have body : (unit:ℝ)*(area T d f+(eta:ℝ)*θ)≤(top (physSlot (4*h^2)):ℝ) := by
    let w:=length (vsub (p d (o i)) (p d (o v)))
    have hi : (numerator (normBand b):ℝ)≤(top (physSlot (w^2)):ℝ) := by
      exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp (bank_checked.2.2 b) _ mem))
    have half_id : 4*h^2=w^2 := by change 4*(w/2)^2=w^2;ring
    rw [half_id,face]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left areaBound _) (by norm_num [unit] : (0:ℝ)≤unit)).trans (bound.trans hi)
  have hit : Exact.Interval.Contains ⟨0,1⟩ h := by simpa [Exact.Interval.Contains] using And.intro h0 h1
  have bill : (slope:ℝ)*Real.arctan x-(m^2-h^2)*x/2+(area T d f+(eta:ℝ)*θ)<limit j := by
    cases id : j
    · exact sound (j:=false) (by simpa only [id] using law) hit body checked.1
    · exact sound (j:=true) (by simpa only [id] using law) hit body checked.2
  rw [turn,fangle,line] at bill
  change -(limit j:ℝ)<cross (Z i) (Z v)/2-area T d f-(slope:ℝ)*g-(eta:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (E.w i)
  have angular : DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (E.w i)=θ:=by rw [face]
  rw [angular];linarith only [bill]
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
