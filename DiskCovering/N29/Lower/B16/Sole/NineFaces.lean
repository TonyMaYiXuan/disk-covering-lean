module

public import DiskCovering.N29.Lower.B16.Sole.NinePrices
public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B16.Sole.NinePrices
meta import DiskCovering.N29.Lower.B16.Sole.RimMeasure

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical BigOperators

theorem frame12 : Frame 12 := by unfold Frame Function.Injective;native_decide

private theorem singles (j : Fin 4) : singleRun (mu j) (ordinary j) ⟨0,22/7⟩ 22=true ∧
    singleRun ((mu j+outer.rate)/2) (joined j/2) ⟨0,22/7⟩ 22=true := by
  have indices : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  obtain rfl | rfl | rfl | rfl := indices j
  · have e : mu 0=27/25 ∧ ordinary 0=38509/100000 ∧ (mu 0+outer.rate)/2=173/200 ∧ joined 0/2=106481/200000 := by decide +kernel
    rw [e.2.2.1,e.2.2.2,e.1,e.2.1]
    exact ⟨ordinary0,joined0⟩
  · have e : mu 1=28/25 ∧ ordinary 1=35967/100000 ∧ (mu 1+outer.rate)/2=177/200 ∧ joined 1/2=103591/200000 := by decide +kernel
    rw [e.2.2.1,e.2.2.2,e.1,e.2.1]
    exact ⟨ordinary1,joined1⟩
  · have e : mu 2=117/100 ∧ ordinary 2=411/1250 ∧ (mu 2+outer.rate)/2=91/100 ∧ joined 2/2=5001/10000 := by decide +kernel
    rw [e.2.2.1,e.2.2.2,e.1,e.2.1]
    exact ⟨ordinary2,joined2⟩
  · have e : mu 3=117/100 ∧ ordinary 3=411/1250 ∧ (mu 3+outer.rate)/2=91/100 ∧ joined 3/2=5001/10000 := by decide +kernel
    rw [e.2.2.1,e.2.2.2,e.1,e.2.1]
    exact ⟨ordinary2,joined2⟩

private theorem priced {w rate cap : ℚ} {x : ℝ} (pos : 0<w)
    (ok : singleRun (rate/w) (cap/w) ⟨0,22/7⟩ 22=true) (lo : 0≤x) (hi : x≤Real.pi) :
    (w:ℝ)*g x-(rate:ℝ)*x≤(cap:ℝ) := by
  have r := singleRun_sound 22 (show Exact.Interval.Contains ⟨0,22/7⟩ x from
    ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩) ok
  have pw : (0:ℝ)<w:=by exact_mod_cast pos
  push_cast at r
  have p:=mul_le_mul_of_nonneg_left r pw.le
  rw [mul_sub,←mul_assoc,show (w:ℝ)*((rate:ℝ)/w)=rate by field_simp,
    show (w:ℝ)*((cap:ℝ)/w)=cap by field_simp] at p
  simpa only [g] using p

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} (P : ShellPatch (positiveOwners d) Q D.labels.1)

private theorem deep_price (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (t : Orientation D.labels) (pos : ∀ f,0<tripleArea d (t.val f))
    {x : Fin n} {f : Finset (Fin n)} (mf : f∈D.labels.1) (xf : x∈f) (j : Fin 4) :
    area t d f-(mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x≤(ordinary j:ℝ) := by
  have size:=(D.incidences.faces f mf).1
  have card:=Finset.card_erase_of_mem xf
  obtain ⟨v,w,vw,eq⟩:=Finset.card_eq_two.mp (show (f.erase x).card=2 by omega)
  have vm:=Finset.mem_erase.mp (eq.symm ▸ Finset.mem_insert_self v {w} : v∈f.erase x)
  have wm:=Finset.mem_erase.mp (eq.symm ▸ Finset.mem_insert_of_mem (b := v) (Finset.mem_singleton_self w) : w∈f.erase x)
  have same:=pos_three mf xf vm.2 wm.2 vm.1.symm wm.1.symm vw
  rw [←same] at mf ⊢
  obtain ⟨R,_,r0,r1,ang,_,areaCap⟩:=original_apex D M hu t pos vm.1.symm wm.1.symm vw mf
  let β:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {x,v,w} x
  have non : 0≤Real.sin (2*β)/2+Real.sin β := by
    rw [Real.sin_two_mul]
    have h:=mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ang.1.le ang.2.le)
      (show 0≤1+Real.cos β by linarith only [Real.neg_one_le_cos β])
    nlinarith only [h]
  have r2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 r1 2) non
  have priceBound:=singleRun_sound 22 (show Exact.Interval.Contains ⟨0,22/7⟩ β from
    ⟨by simpa using ang.1.le,by push_cast;linarith only [ang.2,Real.pi_lt_d6]⟩) (singles j).1
  change area t d {x,v,w}-(mu j:ℝ)*β≤_
  change area t d {x,v,w}≤R^2*(Real.sin (2*β)/2+Real.sin β) at areaCap
  linarith only [areaCap,priceBound,r2]

def charge (P : ShellPatch (positiveOwners d) Q D.labels.1) (t : Orientation D.labels) (f : Finset (Fin n)) :=
  area t d f+∑ i∈slots P f,charged outer.rate t (outerFace P i)

def priceAt (j : Fin 4) (star : Bool) (k : ℕ) : ℚ :=
  if star then (if k=1 then joined j else ordinary j)
  else if k=0 then 13/10 else if k=1 then 195737/100000 else 2*1321/1000

/-- Each outside triangle is charged against its own shell side. In a
two-side central face each such side takes exactly half its true area. -/
theorem face (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (t : Orientation D.labels) (pa : ∀ f,0<tripleArea d (t.val f)) (size : P.size=12)
    {x : Fin n} (C : Circle D Q x) (j : Fin 4) {f : Finset (Fin n)} (mf : f∈F D Q) :
    charge P t f-(if x∈f then (mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x else 0)≤
      (priceAt j (decide (x∈f)) (arity P f):ℝ) := by
  have cycle : Frame P.size:=size.symm ▸ frame12
  let E:=slots P f
  have off:=(Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2
  have counts:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts.counts P size x off mf
  have hf:=(Finset.mem_filter.mp mf).1
  have deg : arity P f=E.card:=rfl
  have upper (i : Fin P.size):=outer_paid_at P outer.rate (by norm_num [outer]) A M hu t pa cycle i
  have inside (i : Fin P.size) (mem : i∈E) : P.inside i=f:=(Finset.mem_filter.mp mem).2
  have inner (i : Fin P.size) (mem : i∈E) : area t d f≤g (phi P i):=
    inside i mem ▸ one_inner P M hu t pa cycle i
  have within (i : Fin P.size) : phi P i≤Real.pi:=by linarith only [(upper i).2.1,Real.pi_pos]
  have half (i : Fin P.size) (mem : i∈E) : area t d f/2+charged outer.rate t (outerFace P i)≤1321/1000 := by
    have check : singleRun (outer.rate/(3/2)) ((1321/1000)/(3/2)) ⟨0,22/7⟩ 22=true := by
      have rate : outer.rate/(3/2)=13/30 := by decide +kernel
      have price : (1321/1000:ℚ)/(3/2)=1321/1500 := by decide +kernel
      rw [rate,price]
      exact pureHalf
    have fee:=priced (w:=3/2) (rate:=outer.rate) (cap:=1321/1000) (by norm_num) check (upper i).1 (within i)
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at fee
    dsimp only [charged];linarith only [fee,(upper i).2.2,inner i mem]
  unfold charge
  change area t d f+(∑ i∈E,charged outer.rate t (outerFace P i))-_≤_
  by_cases z : E.card=0
  · have zero:=Finset.card_eq_zero.mp z
    rw [zero,Finset.sum_empty,add_zero,deg,z]
    by_cases xf : x∈f
    · simpa [xf,priceAt] using deep_price M hu t pa hf xf j
    · simpa [xf,priceAt] using absolute_cap t pa M hu hf
  by_cases one : E.card=1
  · obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
    have im : i∈E:=eq.symm ▸ Finset.mem_singleton_self _
    rw [deg,one,eq,Finset.sum_singleton]
    by_cases xf : x∈f
    · have away (k : Fin P.size) : x≠P.vertices k := by
        intro h
        apply off
        change x∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
        rw [h,←P.vertex_set]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      have both:=inside i im ▸ P.inside_edge i
      have vn:=P.vertices.injective.ne (cycle.1 i).1
      have angle:=angle_original M hf xf both.1 both.2 (away i) (away _) vn
      have e:=actual_edge M hu hf xf both.1 both.2 (away i) (away _) vn
      have align : phi P i≤DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x:=angle ▸ e.corner
      have tax:=mul_le_mul_of_nonneg_left align (show (0:ℝ)≤mu j by exact_mod_cast (gaps j).1)
      have fee:=priced (w:=2) (rate:=mu j+outer.rate) (cap:=joined j) (by norm_num)
        (singles j).2 (upper i).1 (within i)
      simp only [xf,ite_true,decide_true,priceAt,eq_self] 
      push_cast at fee
      dsimp only [charged];nlinarith only [tax,fee,(upper i).2.2,inner i im]
    · have check : singleRun (outer.rate/2) ((195737/100000)/2) ⟨0,22/7⟩ 22=true := by
        have rate : outer.rate/2=13/40 := by decide +kernel
        have price : (195737/100000:ℚ)/2=195737/200000 := by decide +kernel
        rw [rate,price]
        exact pureOne
      have fee:=priced (w:=2) (rate:=outer.rate) (cap:=195737/100000) (by norm_num)
        check (upper i).1 (within i)
      simp [xf,priceAt,charged]
      push_cast at fee
      linarith only [fee,(upper i).2.2,inner i im]
  · have two : E.card=2:=by omega
    have miss : x∉f:=fun h=>by have:=counts.2 h;omega
    obtain ⟨i,k,ne,eq⟩:=Finset.card_eq_two.mp two
    have iMem : i∈E:=eq.symm ▸ Finset.mem_insert_self i {k}
    have kMem : k∈E:=eq.symm ▸ Finset.mem_insert_of_mem (b := i) (Finset.mem_singleton_self k)
    rw [deg,two,eq,Finset.sum_insert (by simpa using ne : i∉({k}:Finset (Fin P.size))),Finset.sum_singleton]
    simp [miss,priceAt]
    linarith only [half i iMem,half k kMem]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice
