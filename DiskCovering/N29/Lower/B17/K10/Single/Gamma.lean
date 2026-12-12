module

public import DiskCovering.N29.Lower.B17.K10.Single.GammaData
public import DiskCovering.N29.Lower.B17.K10.Single.PairPhysical
public import DiskCovering.N29.Lower.Classification.FivePhysicalPrice
public import DiskCovering.N29.Lower.B17.K10.Single.Eight
public import DiskCovering.N29.Lower.B17.K10.Single.Nine
public import DiskCovering.N29.Lower.Classification.RadialGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Gamma
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open Fan.B17Unit22.FanScalar Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical
noncomputable section

theorem support (i:Mode) {θ R L A:ℝ} (dom:θ∈Set.Icc 0 Real.pi) (r0:0≤R) (r1:R≤1)
    (side:L=4*R^2*(Real.sin θ)^2) (cost:A≤R^2*(Real.sin (2*θ)/2+Real.sin θ)) :
    (areaWeight.get i:ℝ)*A+(edgeWeight.get i:ℝ)*L-θ≤(roof.get i:ℝ):=by
  let x:=θ/Real.pi
  have ux : 0≤x ∧ x≤1:=⟨div_nonneg dom.1 Real.pi_pos.le,(div_le_one Real.pi_pos).mpr dom.2⟩
  obtain ⟨k,hk,lo,hi⟩:=DiskCovering.N29.Lower.Classification.RadialGrid.exists_cell 255 (z:=256*x)
    (by linarith only [ux.1]) (by norm_num; linarith only [ux.2])
  let j:Fin 256:=⟨k,by omega⟩
  have where_:(bin j).has x:=by constructor <;> dsimp [Fan.B17Unit22.FanScalar.Band.has,bin,j] <;> push_cast <;> linarith only [lo,hi]
  obtain ⟨ap,aw,v0,h0,ok⟩:=checked i
  obtain ⟨clean,fee⟩:=ok j
  have pos:0<(input i:ℝ):=by exact_mod_cast ap
  have lower:0≤(areaWeight.get i:ℝ):=by exact_mod_cast aw
  have above:(areaWeight.get i:ℝ)≤(input i:ℝ):=by exact_mod_cast (le_max_left (areaWeight.get i) (1/100:ℚ))
  have edge0:0≤(edgeWeight.get i:ℝ):=by exact_mod_cast v0
  have direct:=priced Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.selected_angles (q:=coeff i) clean where_ (0:ℚ)
  rw [show Real.pi*x=θ by dsimp [x];field_simp] at direct
  have paid:=(mul_le_mul_of_nonneg_left (show val (coeff i) θ≤(priceAt samples (coeff i) (bin j) 0:ℝ) by simpa using direct) pos.le).trans
    (by exact_mod_cast fee : (input i:ℝ)*(priceAt samples (coeff i) (bin j) 0:ℝ)≤(roof.get i:ℝ))
  have id : (input i:ℝ)*val (coeff i) θ =
     (input i:ℝ)*(Real.sin (2*θ)/2+Real.sin θ)+4*(edgeWeight.get i:ℝ)*(Real.sin θ)^2-θ:=by
    have co : 1-Real.cos (2*θ)=2*(Real.sin θ)^2:=by rw [Real.cos_two_mul];nlinarith only [Real.sin_sq_add_cos_sq θ]
    dsimp only [coeff,val];push_cast;rw [co];field_simp [pos.ne']; ring
  rw [id] at paid
  let f:=Real.sin (2*θ)/2+Real.sin θ
  have f0:0≤f:=by dsimp [f];rw [Real.sin_two_mul];nlinarith only [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi dom.1 dom.2) (by linarith only [Real.neg_one_le_cos θ]:0≤1+Real.cos θ)] 
  have r2:R^2≤1:=by simpa using pow_le_pow_left₀ r0 r1 2
  have wfi:=mul_le_mul_of_nonneg_right above f0
  have rfi:=mul_le_mul_of_nonneg_right r2 f0
  have a:=mul_le_mul_of_nonneg_left cost lower
  have b:=mul_le_mul_of_nonneg_left rfi lower
  have c:=mul_le_mul_of_nonneg_right r2 (mul_nonneg (show 0≤4*(edgeWeight.get i:ℝ) by positivity) (sq_nonneg (Real.sin θ)))
  rw [side];dsimp only [f] at *;nlinarith only [paid,wfi,rfi,a,b,c]

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}
def apex (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j:Slot10):=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
def sides (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j:Slot10):=verts (side C j)
def theta (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j:Slot10):=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (sides C j) (apex C j)

theorem triangle (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (T:DiskCovering.N29.Lower.Classification.Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) (j:Slot10) (i:Mode) :
    (areaWeight.get i:ℝ)*area T d (sides C j)+(edgeWeight.get i:ℝ)*sqDist (p d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C j)) (p d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C (j+1)))-theta C j≤(roof.get i:ℝ):=by
  let a:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C j;let b:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C (j+1);let o:=apex C j
  have real:=side_real C j
  have size:=(D.incidences.faces _ real).1
  change ({b,a,o}:Finset (Fin n)).card=3 at size
  have diff : o≠a ∧ o≠b ∧ a≠b:=by
    constructor
    · intro same
      have sub : ({b,a,o}:Finset (Fin n))⊆{b,a}:=by simp [same]
      have z:=Finset.card_le_card sub
      have h : ({b,a}:Finset (Fin n)).card≤2:=Finset.card_le_two
      omega
    constructor
    · intro same
      have sub : ({b,a,o}:Finset (Fin n))⊆{b,a} := by
        intro x hx
        simp only [same,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
        tauto
      have z:=Finset.card_le_card sub
      have h : ({b,a}:Finset (Fin n)).card≤2:=Finset.card_le_two
      omega
    · intro same
      have sub : ({b,a,o}:Finset (Fin n))⊆{b,o}:=by simp [same]
      have z:=Finset.card_le_card sub
      have h : ({b,o}:Finset (Fin n)).card≤2:=Finset.card_le_two
      omega
  obtain ⟨dom,R,r0,r1,leg,areaBound⟩:=DiskCovering.N29.Lower.Classification.FiveLink.corner_data M cap T pos real (i:=o) (j:=a) (k:=b)
    (by simp [verts,side,o,apex]) (by simp [verts,side,a,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint]) (by simp [verts,side,b,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint]) diff.1 diff.2.1 diff.2.2
  exact support i dom r0 r1 leg (by simpa only [DiskCovering.N29.Lower.Classification.FivePrice.f,add_comm,theta,sides,o] using areaBound)
theorem angles (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M:CappedMinimum 29 n r d)
    (A:Autonomous d m r D.labels S) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) :
    (∑ j,theta C j)=∑ f∈innerRows D,ownerAngle d f:=by
  have no (v:Core) : sites C v∉positiveOwners d:=by
    have mem : C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose v) ∈ Finset.univ.image C.labels.core :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [C.labels.core_set] at mem
    exact Finset.disjoint_left.mp A.nonowners mem
  have own (j:Slot10):apex C j∈positiveOwners d:=by
    rw [apex,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose];exact (Residual.Bridge.Receiver.BridgeLeaf.rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inner0 (f:Core) : ownerAngle d (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f))=0:=by
    have sub:verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f)⊆S:=(Finset.mem_filter.mp (central_real C f)).2
    have dis:Disjoint (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f)) (positiveOwners d):=Finset.disjoint_left.mpr (fun v hv=>Finset.disjoint_left.mp A.nonowners (sub hv))
    simp [ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis]
  have side1 (j:Slot10) : ownerAngle d (verts (side C j))=theta C j:=by
    have inter:verts (side C j)∩positiveOwners d={apex C j}:=by
      ext i;simp only [verts,side,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl,h⟩
        · exact (no _ h).elim
        · exact (no _ h).elim
        · rfl
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),own _⟩
    simp only [ownerAngle,inter,Finset.sum_singleton,theta,sides]
  simpa only [inner0,side1,Finset.sum_const_zero,zero_add] using sum_rows C M A hn coarse cap (ownerAngle d)

def rodSum (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover):ℝ:=
  ∑ j:Slot10,sqDist (p d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C j)) (p d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.shellPoint C (j+1)))
def sideSum (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels):ℝ:=
  ∑ j:Slot10,area T d (sides C j)
def eta (second:Bool):ℚ:=if second then 9/20 else 1/4
def floor (second:Bool):ℚ:=if second then 232568/10000 else 2484265/100000

theorem mixed (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels)
    (pos:∀f,0<tripleArea d (T.val f)) (one:(origins D hb).card=1) (i:Mode) (second:Bool) :
    -(∑ f∈innerRows D,area T d f)+(eta second:ℝ)*((areaWeight.get i:ℝ)*sideSum C T+(edgeWeight.get i:ℝ)*rodSum C)
      ≤-(floor second:ℝ)+10*(eta second:ℝ)*(roof.get i:ℝ):=by
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>triangle C M cap T pos j i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  rw [angles C M A hn coarse cap] at all
  change (areaWeight.get i:ℝ)*sideSum C T+(edgeWeight.get i:ℝ)*rodSum C-(∑ f∈innerRows D,ownerAngle d f)≤10*(roof.get i:ℝ) at all
  have non:0≤(eta second:ℝ):=by cases second <;> norm_num [eta]
  have dual:=(mul_le_mul_of_nonneg_left all non)
  have hard : (floor second:ℝ)≤(∑ f∈innerRows D,area T d f)-(eta second:ℝ)*(∑ f∈innerRows D,ownerAngle d f):=by
    cases second
    · simpa [eta,floor] using (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.weighted_quarter_strong M A C.patch hn coarse cap T pos one).le
    · simpa [eta,floor] using (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.weighted_nine_strong M A C.patch hn coarse cap T pos one).le
  linarith only [dual,hard]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Gamma
