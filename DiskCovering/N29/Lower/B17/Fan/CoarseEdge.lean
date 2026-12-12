module

public import DiskCovering.N29.Lower.B17.Fan.Telescoping
meta import DiskCovering.N29.Lower.B17.Fan.Telescoping
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.Fan.EndpointDomain
meta import DiskCovering.N29.Lower.B17.Fan.EndpointDomain

@[expose] public section

section
section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual
open DiskCovering.Exact.Certificate
def layersPayload : CompactStream.Payload := ⟨320, String.intercalate "" [
    "0^8S*009EP6A_:*M-jFs07Eh_zhGAc5X.k!#3lPh?E&YRb$ReRCbB%/Pv?)l(#(9r,TSG3IBY*yfa8~M-FoY3yOIkWU?J8A66;U~:H;ei53itB+.~jS,=srw",
    "?+fZ3&,b6Z,h.^N[Mdn]6JAXv[FQisz.uMSfx4Iqm]:F:z^-i:W1Je!kZsFDKlcsXpWHq0vFGqyFI=S9JOo[Z%@afxfo~pw(!pT$XemK!-cjxFw-?s6ZHPf@",
    "VQpDq3IpuikPBn/UlR*o3tS_&v.q1[Qeg]O3slkzg$qycNtX*u3r496L.:VcKG@RG.;uoGeZ@)(mHCE+CeeK4Rp+q3((Am![_:j)*7ZG8;fJlSU_5vlCK[fm",
    "tOA=shz9BXUe/J)MZgFSz:tUpbm$W6U]ZwwUyur_^J5n;UTHabfI0n~*kBo/12/]TU*F,DKX]L5r+Wq9g]2Aw76qlnqFRNc[/F%,[^=&D]paBUx0!/Hdkgw_",
    "/c[&jsl)pH[SV6kKu]mJB/[vFKqiv[rv3#1^8-x,/or((vuF)sFI%Vv.q#kM4*&sr]._B[=E#xum.SIwR:lUafvM~RTfo&cH4dO?=EU)Bm/Fy&14.MIOo5_5",
    "XbJ$)pfkpR=E?I-vqQ?J[9nSDtsgs)]);sMc+c8h&o,~:4P(yTo?~nnUysbepD2d-=H@N$=7X1OQ4RXWH:eJOsLA=rm/9=peEj-CATas]8jwLwIDoRqnhT5V",
    "[)=D$XY&D4OK?F/?Unjmqh=(]$M*!?u4j6$Uh^k&O]=+5d.5c.4Yhz(5aFYxhP9+MTVUBG19v1F2dodE=FS%Gm].h5-1nc4SL6bp"
  ]⟩
def layers : Array (Array Int) :=
  let flat := layersPayload.decode.getD #[]
  Array.ofFn (n := 10) fun i => flat.extract (32 * i.val) (32 * i.val + 32)
def floor : Int := -369141000
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual
end

/-! The alternative 32-bin source trace shares a single state at each owner
but starts at the real shell 4. The ten potentials are indexed by nine
actual consecutive SOO fans. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def route := steps.drop 3++steps.take 3
def boundary (i : Nat) := if i<9 then (route.getD i default).first else (route.getD 8 default).last
def fee (j : Nat) (k : Fin 32) : Int := ((layers[j]?).getD #[])[k.val]?.getD 0
def band (x : ℝ) (k : Fin 32) := (ownerGrid 32 k.val:ℝ)≤x ∧ x≤(ownerGrid 32 (k.val+1):ℝ)

theorem actual_route : route= (List.range 9).map (fun j => route.getD j default) ∧ route.Perm steps ∧
    (∀ j : Fin 9, (route.getD j.val default).first=boundary j.val ∧ (route.getD j.val default).last=boundary (j.val+1)) ∧
    layers.size=10 ∧ layers.toList.all (fun a => decide (a.size=32))=true ∧
    (∀ i : Fin 32,fee 0 i=0 ∧ floor≤fee 9 i) ∧ (upper+881/10000:ℚ)<2*price*(31415/10000)+(floor:ℚ)/unit := by
  native_decide

theorem actual_contradiction {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (localPrice : ∀ j : Fin 9, let s := route.getD j.val default
      ∀ a b : Fin 32, band (length (scaled d label (owner s.first).val)) a →
        band (length (scaled d label (owner s.last).val)) b →
        (fee (j.val+1) b:ℝ)-(fee j.val a:ℝ)≤(unit:ℝ)*charge word (scaled d label) s) : False := by
  let p := scaled d label
  obtain ⟨indices,perm,glue,_,_,ends,gap⟩ := actual_route
  obtain ⟨_,_,vf,_,_,physical,_⟩ := source_checked
  have D := from_original word freq L.covering cap H vf real
  obtain ⟨idx,bins⟩ := owner_bins D L coarse 31
  let z (i : Nat) := idx (owner (boundary i))
  let f (i : Nat) : ℝ := fee i (z i)
  let w (i : Nat) := charge word p (route.getD i default)
  have paid (j : Nat) (m : j<9) : f (j+1)-f j ≤ (unit:ℝ)*w j := by
    let i : Fin 9 := ⟨j,m⟩
    obtain ⟨src,dst⟩ := glue i
    apply localPrice i (z j) (z (j+1))
    · rw [src];exact bins _
    · rw [dst];exact bins _
  have cost (k : Nat) (hk : k≤9) : f k-f 0≤(unit:ℝ)*((List.range k).map w).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      have before := ih (by omega)
      have pay := paid k (by omega)
      rw [List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mul_add]
      linarith only [before,pay]
  have start : f 0=0 := by change (fee 0 (z 0):ℝ)=0;rw [(ends _).1];norm_num
  have done : (floor:ℝ)≤f 9 := by change (floor:ℝ)≤(fee 9 (z 9):ℝ);exact_mod_cast (ends (z 9)).2
  have h := cost 9 (by decide)
  rw [start,sub_zero] at h
  have same : ((List.range 9).map w).sum=(steps.map (charge word p)).sum := by
    have a := (perm.map (charge word p)).sum_eq
    rwa [indices,List.map_map] at a
  rw [same] at h
  have bound : (floor:ℝ)/(unit:ℝ)≤(steps.map (charge word p)).sum :=
    (div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr (by simpa only [mul_comm] using done.trans h)
  have upperPart := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar.actual_central L freq cap real
  rw [exact_ledger D steps physical] at upperPart
  have strict : (upper:ℝ)+881/10000<2*(price:ℝ)*(31415/10000)+(floor:ℝ)/(unit:ℝ) := by
    have castGap := (Rat.cast_lt (K:=ℝ)).2 gap
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_divInt,
      Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat] using castGap
  have πlo := mul_le_mul_of_nonneg_left (show (31415/10000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d4])
      (show 0≤2*(price:ℝ) by norm_num [price])
  linarith only [bound,upperPart,strict,πlo]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual
end

/-! A scalar outer-edge lower bound applies on the entire physical domain of
each selected pair of endpoint bins, including the original clipped jump. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
open Geometry.Basic (cross length vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar

def score : Coeff := ⟨0,-eta,1⟩
def gridBand (i : Fin 64) : Band := ⟨(i.val:ℚ)/64,((i.val:ℚ)+1)/64⟩

theorem raw_upper {R β : ℝ} (rr : R∈Set.Icc (0:ℝ) 1) (span : β∈Set.Icc (0:ℝ) Real.pi) :
    R^2*(Real.sin (2*β)/2+Real.sin β)+(eta:ℝ)*β≤91/50 := by
  have chans : ∀ i : Fin 64, (gridBand i).ok ∧ priceAt samples score (gridBand i) 0≤91/50 := by native_decide
  let T := β/Real.pi
  have end0 : ((0:Nat):ℝ)/64≤T := by simpa [T] using div_nonneg span.1 Real.pi_pos.le
  have end1 : T≤((63+1:Nat):ℝ)/64 := by norm_num;exact (div_le_one Real.pi_pos).mpr span.2
  obtain ⟨i,lo,hi⟩ := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.bin (fun k : Nat => (k:ℝ)/64) T (n:=63) end0 end1
  have fd := (chans i).1
  have sub : (gridBand i).has T := by
    constructor
    · simpa [gridBand] using lo
    · simpa [gridBand] using hi
  have q := priced trig_checked (q:=score) fd sub 0
  have peak : (priceAt samples score (gridBand i) 0:ℝ)≤91/50 := by
    have h := (Rat.cast_le (K:=ℝ)).2 (chans i).2
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have mult : Real.pi*T=β := by dsimp [T];field_simp
  rw [mult] at q
  have value : val score β - ((0:ℚ):ℝ)*β=Real.sin (2*β)/2+Real.sin β+(eta:ℝ)*β := by
    norm_num [val,score]
  rw [value] at q
  have area : 0≤Real.sin (2*β)/2+Real.sin β := by
    rw [Real.sin_two_mul]
    have c : 0≤1+Real.cos β := by linarith only [Real.neg_one_le_cos β]
    nlinarith only [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi span.1 span.2) c]
  have square := (sq_le_sq₀ rr.1 (by norm_num : (0:ℝ)≤1)).mpr rr.2
  nlinarith only [q,peak,mul_le_mul_of_nonneg_right square area]

def delta (j : Nat) : ℚ := if j=1 then 29/50 else 56/125
def slope (a b : Fin 32) (t : ℚ) := ownerGrid 32 a.val*ownerGrid 32 b.val/2*(1-t^2/6)-(price-eta)
def edge (j : Nat) (a b : Fin 32) : ℚ := min 0 (slope a b (delta j)*delta j)-91/50

theorem cap_arc : earCap≤28/125 := by
  have s : (1/(q:ℝ))<((Exact.Interval.RationalTrig.sinRadianBounds (28/125)).1:ℝ) := by
    exact_mod_cast (show 1/q<(Exact.Interval.RationalTrig.sinRadianBounds (28/125)).1 by native_decide)
  apply le_of_lt
  apply (Real.arcsin_lt_iff_lt_sin (by norm_num [q] : 1/(q:ℝ)∈Set.Icc (-1) 1)
    (by constructor <;> linarith only [Real.pi_gt_three] : (28/125:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2))).mpr
  exact s.trans_le (by simpa using (Exact.Interval.RationalTrig.sinRadian_enclosed (28/125) (by norm_num)).1)

theorem actual_turn {w : List Int} {p : Nat→Point} (D : Ring w p) {j : Nat} (jm : j∈1::ordinary)
    (pos : 0≤angle p j) : angle p j≤(delta j:ℝ) := by
  rcases List.mem_cons.mp jm with rfl | ord
  · obtain ⟨o,h⟩ := D.common 1
    change ∀ i∈[17,0,2],sqDist (p i) o≤1 at h
    obtain ⟨x,y,x0,_,sq,ball,_⟩ := midpoint_cap (p 0) (p 2) (p 17) o 1 (by norm_num)
        (by simpa using h 0 (by decide)) (by simpa using h 2 (by decide)) (by simpa using h 17 (by decide))
    have x1 : x≤1 := by nlinarith only [x0,ball,sq_nonneg y]
    have bound := chord_turn (p 0) (p 2) x x0 x1 sq (D.radial 0).1 (D.radial 2).1 pos
    change Geometry.Basic.SignedAngle.value (p 0) (p 2)≤_
    norm_num [delta];linarith only [bound,x1]
  · have matchOrd : ∀ h∈ordinary, h≠1 ∧ h<17 ∧ chord h=(h,(h+1)%17) := by native_decide
    obtain ⟨nj,jl,eq⟩ := matchOrd j ord
    have h := capped_handover D ⟨j,jl⟩
    dsimp only [angle];rw [eq];simp only [delta,ite_eq_right nj,Rat.cast_div,Rat.cast_ofNat]
    exact (le_abs_self _).trans (h.trans (by
      change clippedFoot (length (p j))+clippedFoot (length (p ((j+1)%17)))≤56/125
      unfold clippedFoot
      linarith only [min_le_right (foot (length (p j))) earCap,min_le_right (foot (length (p ((j+1)%17)))) earCap,cap_arc]))

theorem scalar {j : Nat} (a b : Fin 32) {u v t : ℝ}
    (a0 : (ownerGrid 32 a.val:ℝ)≤u) (b0 : (ownerGrid 32 b.val:ℝ)≤v)
    (t0 : 0≤t) (t1 : t≤(delta j:ℝ)) :
    (edge j a b:ℝ)≤u*v*Real.sin t/2-((price:ℝ)-(eta:ℝ))*t-91/50 := by
  have rates : 0≤delta j ∧ delta j≤1 := by unfold delta;split <;> norm_num
  have f : ∀ i : Fin 32,0≤ownerGrid 32 i.val := by native_decide
  have tmax : (delta j:ℝ)≤1 := by exact_mod_cast rates.2
  have A : (0:ℝ)≤ownerGrid 32 a.val := by exact_mod_cast f a
  have B : (0:ℝ)≤ownerGrid 32 b.val := by exact_mod_cast f b
  have P := mul_le_mul a0 b0 B (A.trans a0)
  have sin0 := Real.sin_nonneg_of_nonneg_of_le_pi t0 (t1.trans (tmax.trans (by linarith [Real.pi_gt_three])))
  have sine := DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot.sine_linear t0 t1
  have product := mul_le_mul_of_nonneg_right P sin0
  have affine := mul_le_mul_of_nonneg_left sine (mul_nonneg A B)
  have pos : 0≤(delta j:ℝ) := by exact_mod_cast rates.1
  have low : (min 0 (slope a b (delta j)*delta j):ℝ)≤(slope a b (delta j):ℝ)*t := by
    by_cases s : 0≤slope a b (delta j)
    · have m : (min 0 (slope a b (delta j)*delta j):ℚ)≤0 := min_le_left _ _
      exact (show (min 0 (slope a b (delta j)*delta j):ℝ)≤0 by exact_mod_cast m).trans
        (mul_nonneg (by exact_mod_cast s) t0)
    · have m := min_le_right (0:ℚ) (slope a b (delta j)*delta j)
      apply (show (min 0 (slope a b (delta j)*delta j):ℝ)≤(slope a b (delta j):ℝ)*(delta j:ℝ) by exact_mod_cast m).trans
      exact mul_le_mul_of_nonpos_left t1 (by exact_mod_cast le_of_not_ge s)
  dsimp only [edge,slope] at low ⊢
  push_cast at low ⊢
  nlinarith only [product,affine,low]

theorem physical_edge {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (a b : Fin 32) {j : Nat} (jm : j∈1::ordinary)
    (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).1)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).2)) b) :
    (edge j a b:ℝ)≤net word (scaled d label) j := by
  let p := scaled d label
  have D := from_original word freq L.covering cap H source_checked.2.2.1 real
  have turn := consecutive_cross D L order H jm
  have tpos : 0≤angle p j := by
    have crossPos : 0≤cross (p (chord j).1) (p (chord j).2) := turn.le
    simpa only [angle,Geometry.Basic.SignedAngle.value,ite_eq_left crossPos] using
      (Geometry.Basic.VectorAngle.angle_mem_Icc (p (chord j).1) (p (chord j).2)).1
  have lo := scalar a b left.1 right.1 tpos (actual_turn D jm tpos)
  obtain ⟨R,rl,ru,_,_,net0⟩ := face_charge L freq cap real jm
  have bound := raw_upper ⟨rl,ru⟩ (Geometry.Basic.VectorAngle.angle_mem_Icc (vsub (p (chord j).1) (p ((fs word j).getD 0 0)))
    (vsub (p (chord j).2) (p ((fs word j).getD 0 0))))
  change R^2*(Real.sin (2*shellAngle word p j)/2+Real.sin (shellAngle word p j))+(eta:ℝ)*shellAngle word p j≤91/50 at bound
  linarith only [lo,bound,net0]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
