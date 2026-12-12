module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipExit
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWords
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitSecondMetric
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitValence
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderInvoice
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderSteps
public import DiskCovering.N29.Lower.B17.K10.Single.CompleteBank
meta import DiskCovering.N29.Lower.B17.K10.Single.CompleteBank
public import DiskCovering.N29.Lower.B17.K10.Single.CompleteClock
meta import DiskCovering.N29.Lower.B17.K10.Single.CompleteClock
public import DiskCovering.N29.Lower.B17.K10.Zero.GradedCore
meta import DiskCovering.N29.Lower.B17.K10.Zero.GradedCore
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitLedger
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansProduct
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitProfiles
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitSecondMetric
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitLedger

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical Fin.NatCast

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem floor_sum {ι:Type} (l:List ι) (f:ι→ℝ) (q:ℝ) (h:∀i∈l,q≤f i): l.length*q≤(l.map f).sum:=by
  induction l with
  | nil=>simp
  | cons x xs ih=>
    have a:=h x (by simp);have b:=ih (fun i m=>h i (by simp [m]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one];linarith only [a,b]

theorem pay (s:Chart) (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (_inner:Inner D S) (one:(origins D hb).card=1)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (key:C.key=421) (walk:cyc s=Z.row.walk) (c:Charge) (valid:chargeScope s c=true) : Charged W s c:=by
  obtain ⟨lo,hi,_,_,phase,owner,_,_,_⟩:=of_decide_eq_true valid
  by_cases insideGroup:2≤c.kind ∧ c.kind≤13
  · exact local_charged s W Z sy M cap key walk c insideGroup.1 insideGroup.2 valid
  have types:c.kind=1 ∨ c.kind=14 ∨ c.kind=15 ∨ c.kind=16 ∨ c.kind=17 ∨ c.kind=18 ∨ c.kind=19 ∨
      c.kind=20 ∨ c.kind=21 ∨ c.kind=22:=by omega
  rcases types with h|h|h|h|h|h|h|h|h|h
  all_goals
    simp only [Charged,Charge.parameters,Charge.equality,Charge.fee,h,Bool.beq_eq_decide_eq,
      eval_add,eval_times,re_value,im_value,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,
      Rat.cast_mul,Rat.cast_pow,neg_one_mul]
    norm_num only [Nat.reduceEqDiff,decide_false,Bool.or_false,Bool.false_eq_true,ite_false]
  · rw [eval_list];simp only [norm_value]
    exact sum_len (fullRange s) _ _ (size_at W Z sy M s walk)
  · rw [eval_list];simp only [norm_value]
    have price:=sum_len (fullShell s) _ _ (fun i m=>(shell_cap W Z sy M coarse cap s walk i m).2)
    simpa [fullShell] using price
  · rw [eval_list];simp only [norm_value]
    have price:=floor_sum (fullShell s) _ _ (fun i m=>(shell_cap W Z sy M coarse cap s walk i m).1)
    have len : (fullShell s).length=(cyc s).length := List.length_map ..
    rw [len] at price
    push_cast
    simpa only [Rat.cast_sub,Rat.cast_ofNat,←neg_mul] using neg_le_neg price
  · have price:=cross_sum W Z sy M coarse cap s walk;norm_num;linarith only [price]
  · have q:=phase h
    have v:=evolution W Z sy M coarse cap s walk c.j c.h q.1 q.2
    simpa [xNode,Rat.cast_sub,Rat.cast_ofNat] using v
  · obtain ⟨jmax,positive,limit⟩:=owner h
    let k:Fin 5:=⟨c.h-1,by omega⟩;let d:Fin 11:=⟨c.h,by omega⟩
    have inc:k.val+1=d.val:=by dsimp [k,d];omega
    have ix:((c.h-1:Nat):Fin 5)=k:=Fin.ext (Nat.mod_eq_of_lt k.isLt)
    obtain ⟨chk,a,b⟩:=ownerArc_valid k
    rw [inc] at a b
    have price:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderArc.original W M coarse cap E short (c.j:Slot10) d (ownerArcs.get k)
      chk a.le b.ge
    rw [ix];simpa [d] using price
  · rw [eval_list,←List.ofFn_eq_map,List.sum_ofFn];simp only [rod_value]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun j _=>by dsimp [sqDist]; positivity))
  · let k:Fin 5:=c.j
    have fee:=variation_charge W M coarse cap E short k
    have non:=variation_nonneg W M coarse cap E short ((rotationPrices.get k).phase:ℝ)
    exact fee.trans (sub_le_self _ non)
  · let z:=deepIndex c.j
    rw [eval_list];simp_rw [eval_times,rod_value]
    have each(t:Core) (m:t∈adjacentCore z):
        ((1723/5000:ℚ):ℝ)*sqDist (W.V (coreNode z)) (W.V (coreNode t))≤4*((1723/5000:ℚ):ℝ):=by
      have edge:=adjacent_bound W c.j t m key;norm_num at *;linarith only [edge]
    have sum:=sum_len (adjacentCore z) _ _ each
    calc
      _ ≤ ((adjacentCore z).length:ℝ)*(4*((1723/5000:ℚ):ℝ)) := sum
      _ = _ := by push_cast; ring
  · simpa [eval_add,eval_times,Rat.cast_neg,Rat.cast_add,Rat.cast_mul,add_assoc] using
      weighted W M A hn full coarse cap one E short key (c.j:Fin 12)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
open scoped BigOperators Classical

def choices (a:Fin 4):Book:=⟨421,false,[],rings.flatMap DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Book.leaves++((book.filter (fun c=>c.shape==a)).map Chart.leaf)⟩
theorem exhaustive : ∀ k:Fin 4,tree (choices k) 20 1 root=true:=by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem chart (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (key:C.key=421) (sw:W.swap=false) (s:Chart) (mem:s∈book) (walk:cyc s=Z.row.walk)
    (box:s.leaf.window.contains (boxPoint W)) : False:=by
  have test:=List.all_eq_true.mp checked.2 s mem
  obtain ⟨p,rows⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨usable,radius⟩:=Bool.and_eq_true_iff.mp p
  have grades:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 ∧ 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key:=by rw [key]; decide +kernel
  apply impossible s.base s.leaf usable W.V
  intro l present
  have orig:l∈s.base.laws:=by simpa [Chart.leaf] using present
  obtain ⟨⟨v,weight⟩,hm,eq⟩:=List.mem_map.mp orig
  subst l
  have ok:=List.all_eq_true.mp rows (v,weight) hm
  cases v with
  | inl l=>
    exact original_rule W Z M A hn full coarse cap inner one grades.1 grades.2.1 grades.2.2 s.base s.leaf
      key.symm sw.symm box radius l ok
  | inr a=>
    apply (charge_rewrite W s a).mpr
    exact pay s W Z sy M A hn full coarse cap inner one E short key walk a ok

/-- All four possible frontiers of the remaining marked two-six disk, including the eight-event row. -/
theorem original (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (key:C.key=421) (sw:W.swap=false) : False:=by
  let X:=complete W Z
  have same:X.swap=false:=sw
  have sy:sync X Z:=synchronized W Z
  obtain ⟨q,walk⟩:=actual_cycle X Z key
  have unavailable:=common X Z M A hn full coarse cap inner one key same
  obtain ⟨v,vm,b,inside,steps,depth,code,road,atBox⟩:=choose (choices q) 20 1 root _ (ratio_root X) (exhaustive q)
  have actual:v.window.contains (boxPoint X):=atBox ▸ inside
  rcases List.mem_append.mp vm with ring|tail
  · obtain ⟨s,mem,found⟩:=List.mem_flatMap.mp ring
    exact unavailable ⟨s,mem,v,found,actual⟩
  · obtain ⟨s,m,id⟩:=List.mem_map.mp tail
    obtain ⟨bm,sh⟩:=List.mem_filter.mp m
    have shape:s.shape=q:=beq_iff_eq.mp sh
    exact chart X Z sy M A hn full coarse cap inner one E short key same s bm
      (by simpa only [cyc,shape] using walk) (by simpa only [id] using actual)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
open scoped BigOperators Classical

def marked (k:Cell) (near:Bool):Bool:=books.any (fun s=>decide (s.key=k ∧ s.swap=near))
def dispatched (k:Cell) (near:Bool):Bool:=marked k near || decide (k=421 ∧ near=false)
def eliminated (k:Cell):Bool:=dispatched k false && dispatched k true

theorem mark421 : marked 421 true=true ∧ eliminated 421=true ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked 421=true:=by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

theorem marked_original (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (event:dispatched C.key W.swap=true) : False:=by
  rcases Bool.or_eq_true_iff.mp event with old|extra
  · obtain ⟨s,mem,ok⟩:=List.any_eq_true.mp old
    exact excluded_mark W Z M A hn full coarse cap inner one ⟨s,mem,of_decide_eq_true ok⟩
  · obtain ⟨key,id⟩:=of_decide_eq_true extra
    obtain ⟨offset⟩:=ear_offset C one
    have short:∀ j,paidRun C.cumulative j≤3:=at_most_three M A hn coarse cap full C one
    exact original W Z M A hn full coarse cap inner one offset short key id

theorem remaining (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (adj:Adjacent D S) (one:(origins D hb).card=1) (link:Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked C.key=true) :
    eliminated C.key=false:=by
  obtain ⟨F⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.frame M cap adj
  have joint : ∃ f∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key, 10∈f ∧ 11∈f := by
    unfold Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked at link
    exact of_decide_eq_true link
  obtain ⟨R⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.original F C inner (decide_eq_true joint)
  obtain ⟨Z⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.winding C F R M cap
  obtain ⟨W,same⟩:=actual_with_frame C M A cap inner adj F
  let wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C:=same.symm ▸ Z
  cases value:eliminated C.key with
  | false=>rfl
  | true=>
    have both:=Bool.and_eq_true_iff.mp value
    have visited:dispatched C.key W.swap=true:=by cases W.swap <;> first | exact both.1 | exact both.2
    exact False.elim (marked_original W wind M A hn full coarse cap inner one visited)

/-- The near site and the handedness are chosen from the original diagram. Both marks are exhausted. -/
theorem excludes421 (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (adj:Adjacent D S) (one:(origins D hb).card=1):C.key≠421:=by
  intro key
  have done:=remaining C M A hn full coarse cap inner adj one (key.symm ▸ mark421.2.2)
  have impossible:(true:Bool)=false:=mark421.2.1.symm.trans (key ▸ done)
  cases impossible
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset ear_offset high source_member word)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner inner innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.Geometry.Basic (length sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter SinglePair.ProviderMoments
open scoped Classical BigOperators
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

structure Chart (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) where
  ear : EarOffset (origins D hb) C.frame C.cumulative
  allowed : word ear∈DiskCovering.N29.Lower.B17.B17Unit22.words
  layout : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C
  front : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding layout.frame C
  each : ∀ (p:Central.Classification.SeventeenCentral.Catalog.Pose),Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p →
    ∃ (_U:Frontier.Aligned layout.frame C ear p) (i:Fin book.size),
      (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C ear p).cuts=(restored book[i.val]).toArray ∧
      Finset.univ.image (Frontier.originalFace C ear p)=D.labels.1 ∧
      Geometry (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C ear p) ∧ wrongProfile (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C ear p)=false ∧
      ∀ u v a b,TipStar.paired (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C ear p) u v a b=false
  provider_bill : (∀ j,0≤DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerGap layout j ∧
      DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerGap layout j≤min (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerCap:ℝ)
        ((width C.cumulative C.pose (j+1):ℝ)*(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerStepCap:ℝ))) ∧
      (∑ j,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerGap layout j)=1
  radial_price : ∀ p:ℝ,2*((q:ℝ)-1)^2*(∑ j,penalty p (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerGap layout j))≤variation (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.owners layout) p
  joint : (698/5:ℝ)≤(∑ j:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Slot10,sqNorm (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.owners layout j))+(1/2)*variation (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.owners layout) (1/10)
  passed : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked C.key (word ear)=false
  marked : SinglePair.CompleteFrontier.eliminated C.key=false
  originalRoutes : ∀ (p:Central.Classification.SeventeenCentral.Catalog.Pose), Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p → ∀ (bank:Array DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record),
    (∀ (i:Nat) (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record),bank[i]?=some c → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.checked c=true) → ∀ route,
    Ledger.applies bank C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C ear p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.usedWord (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.oriented C.cumulative p) (word ear)) route=false
  central : ∃ t,SingleOrbitFans.Central.find C.key=some t ∧
    (∑ f∈innerRows D,area layout.T d f)-(9/20:ℝ)*(∑ f∈innerRows D,ownerAngle d f)≤(SingleOrbitFans.Central.roof t:ℝ)
  metric : ∀ (p : Central.Classification.SeventeenCentral.Catalog.Pose), Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p →
    Frontier.radialConsistent (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C ear p) (Frontier.seams front p)
  tariffs : SingleOrbitFans.Valence.Paid C layout.T
  cuts : ∀ (i:Fin front.row.walk.length),let e:=front.row.walk.get i
    SinglePair.CompleteFrontier.Incidence (layout.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.shellNode e.a)) (layout.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.shellNode e.b))
      (layout.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceNode (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceCore e.inner))) (layout.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceNode e.outer))
      (SinglePair.CompleteFrontier.event layout front i) layout.V

structure Supply (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (hb:(positiveOwners d).card=17)
    (cv:covers n d r) extends DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.Supply D Q hb cv where
  original : Nonempty (Chart (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.coordinates toSupply.toSource))

theorem supply (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (A:Autonomous d m r D.labels Q)
    (P:ShellPatch (positiveOwners d) Q D.labels.1) (hn:n=29) (coarse:10/49≤r)
    (inner:Inner D Q) (near:Adjacent D Q) (full:Q=Finset.univ\positiveOwners d) (src:Nonempty (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.Supply D Q hb M.covering)) :
    Nonempty (Supply D Q hb M.covering):=by
  obtain ⟨S⟩:=src
  let C:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.coordinates S.toSource
  obtain ⟨e⟩:=ear_offset C S.one_ear
  have short:=S.toSource.single S.one_ear
  have ok:=source_member e short
  obtain ⟨F,Z,_,_⟩:=S.frontier
  obtain ⟨W,eq⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.actual_with_frame C M A cap inner near F
  have wind:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C:=eq.symm ▸ Z
  have pay:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.edge_bill W M coarse cap e short
  have narrow:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.width_cap W M coarse cap e short
  obtain ⟨low,high,_⟩ :
      Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 ∧ C.key∉DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.firstSixes :=
    S.one_degrees S.one_ear
  have order : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key:=(min_le_left ..).trans (le_max_left ..)
  have choice : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7:=by omega
  have fan:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.survives C e M A hn coarse cap inner low choice
  have marked:=SinglePair.CompleteFrontier.remaining C M A hn full coarse cap inner near S.one_ear (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.linked C M A inner near)
  have winding (p:Central.Classification.SeventeenCentral.Catalog.Pose) (hp:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
      Geometry (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C e p):=by
    obtain ⟨U⟩:=Frontier.original C M cap e ok p hp W.frame
    exact Frontier.geometry U wind cap
  refine ⟨⟨S,⟨⟨e,ok,W,wind,?_,⟨fun j=>⟨(pay.1 j).1,le_min (pay.1 j).2 (narrow j)⟩,pay.2⟩,
    spent W M coarse cap e short,SinglePair.ProviderMoments.joint W M A e short hn full coarse cap,
    fan,marked,fun p hp bank paid route=>Ledger.original C M cap A hn full coarse e ok fan p hp bank paid route (winding p hp),
    SingleOrbitFans.Central.original C M A hn coarse cap inner W.T W.positive low choice,
    Frontier.physical_radial C M cap e ok wind, SingleOrbitFans.Valence.physical C M A P hn coarse cap W.T W.positive low choice,
    SinglePair.CompleteFrontier.geometry W wind M cap⟩⟩⟩⟩
  intro p agrees
  obtain ⟨U⟩:=Frontier.original C M cap e ok p agrees W.frame
  obtain ⟨i,eq⟩:=actual_slot C e ok p
  exact ⟨U,i,eq,Frontier.all_faces U hn,Frontier.geometry U wind cap,profile C M A hn full coarse cap e ok p agrees,
    TipStar.actual C M A P hn coarse cap e ok p agrees⟩
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
