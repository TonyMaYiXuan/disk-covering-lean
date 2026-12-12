module

public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits
public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepExit

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open B15.PositiveCells.ShellFan Classification.ShortCaps DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators

def receiver {n : ℕ} (h : n=11) (p : Placement) (j : Rim) := (p.site j).cast h.symm

def portEquiv (p : Placement) : Rim ≃ Rim :=
  (if p.back then Equiv.addRight (1:Rim) else Equiv.refl _).trans p.rimEquiv

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=Q M.diagram)
theorem no_jump (none : ears M.diagram=0) (i : Fin P.size) (j : Fin (width M P full i)) :
    jump M P full i j=1:=by
  have em:=Finset.card_eq_zero.mp ((B18.Planar.B18Actual.RunGeometry.ear_count M P full (by omega)).trans none)
  rcases jump_shape M P full (by omega) i j with h|h
  · exact h.1
  · have tagged : (⟨i,j⟩ : Port M P full)∈B18.Planar.B18Actual.RunGeometry.marked M P full:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩
    rw [em] at tagged
    exact (Finset.notMem_empty _ tagged).elim

theorem zero_steps (none : ears M.diagram=0) (i : Fin P.size) :
    B18.Planar.B18Actual.RunGeometry.steps M P full i=width M P full i:=by
  rw [B18.Planar.B18Actual.RunGeometry.sum_steps,Finset.sum_congr rfl (fun j _=>no_jump M P full none i j)]
  simp

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan (width)
open Fin.NatCast
open scoped BigOperators

structure Code where
  step : Rim→Fin 4
  ear : Option (Rim × Fin 3)

def advance (w : Code) (i : Rim) := (w.step i).val
def fee (w : Code) (i : Rim) : ℕ := match w.ear with
  | none=>0
  | some (j,_)=>if i=j then 1 else 0

def widthAt (w : Code) (i : Rim) := advance w i-fee w i

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (p : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement) (full : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def rimOrder {n : ℕ} (h : n=11) (q : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement) : Rim ≃ Fin n :=
  q.rimEquiv.trans (finCongr h.symm)

theorem order_apply {n : ℕ} (h : n=11) (q : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement) (i : Rim) :
    rimOrder h q i=receiver h q i:=by
  change (q.rimEquiv i).cast h.symm=(q.site i).cast h.symm;rw [DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.site_equiv]

structure Synchronized (w : Code) : Prop where
  steps : ∀i,advance w i=B18.Planar.B18Actual.RunGeometry.steps M P full (receiver hk p i)
  widths : ∀i,widthAt w i=width M P full (receiver hk p i)
  total : (∑i,advance w i)=17
  flag : (w.ear.isSome.toNat)=ears D
  location : ∀j : Rim,∀a : Fin 3,w.ear=some (j,a) →
    a.val+2≤advance w j ∧ ∃q : Port M P full,B18.Planar.B18Actual.RunGeometry.marked M P full={q} ∧
      q.1=receiver hk p j ∧ (if p.back then advance w j-2-q.2.val else q.2.val)=a.val

theorem one_width {q : Port M P full} (unique : B18.Planar.B18Actual.RunGeometry.marked M P full={q}) (s : Fin P.size) :
    B18.Planar.B18Actual.RunGeometry.steps M P full s=width M P full s+(if s=q.1 then 1 else 0):=by
  have mark (i : Fin P.size) (j : Fin (width M P full i)) :
      jump M P full i j=2 ↔ (⟨i,j⟩ : Port M P full)=q:=by
    rw [←Finset.mem_singleton (a:=q),←unique];simp [B18.Planar.B18Actual.RunGeometry.marked]
  have tick (i : Fin P.size) (j : Fin (width M P full i)) :
      jump M P full i j=1+(if (⟨i,j⟩:Port M P full)=q then 1 else 0):=by
    by_cases h:(⟨i,j⟩:Port M P full)=q
    · rw [ite_eq_left h,(mark _ _).mpr h]
    · rw [ite_eq_right h,add_zero]
      have off:=mt (mark _ _).mp h
      by_cases hc : right M P full i j=N M.diagram (left M P full i j) <;> simp [jump,hc] at off ⊢
  rw [B18.Planar.B18Actual.RunGeometry.sum_steps];simp_rw [tick];rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  congr 1
  rcases q with ⟨i,k⟩
  by_cases e:s=i
  · subst s
    simp [Finset.sum_ite_eq']
  · have off (j : Fin (width M P full s)) : (⟨s,j⟩ : Port M P full)≠⟨i,k⟩:=fun h=>e (congrArg Sigma.fst h)
    simp [off,e]

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17) (few : ears D≤1) :
    ∃w : Code,Synchronized M P hk p full w:=by
  let E:=rimOrder hk p
  let s (i : Rim): Fin 4:=⟨B18.Planar.B18Actual.RunGeometry.steps M P full (E i),
    by have bound:=Rings.FourStep.steps_le_three M P full hm hb (E i);omega⟩
  have labels (i : Rim) : E i=receiver hk p i:=order_apply hk p i
  have sum : (∑i,(s i).val)=17:=by
    change (∑i,B18.Planar.B18Actual.RunGeometry.steps M P full (E i))=17
    rw [Equiv.sum_comp]
    have span := Classification.ShortCaps.mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
    simpa only [B18.Planar.B18Actual.RunGeometry.sum_steps,hb] using (runs_of_span M P full span).total
  have count:=B18.Planar.B18Actual.RunGeometry.ear_count M P full few
  by_cases zero:ears D=0
  · let w : Code:=⟨s,none⟩
    refine ⟨w,fun i=>by dsimp only [advance,w,s];exact congrArg (B18.Planar.B18Actual.RunGeometry.steps M P full) (labels i),?_,sum,by simp [w,zero],?_⟩
    · intro i;change (s i).val-0=_
      rw [Nat.sub_zero];change B18.Planar.B18Actual.RunGeometry.steps M P full (E i)=_
      rw [labels,zero_steps M P full zero]
    · intro j a h;cases h
  have one : ears D=1:=by omega
  obtain ⟨q,unique⟩:=Finset.card_eq_one.mp (count.trans one)
  let j:=E.symm q.1
  have ej : E j=q.1:=E.apply_symm_apply _
  have paid:=one_width M P full unique q.1
  rw [ite_eq_left rfl] at paid
  have val : (s j).val=B18.Planar.B18Actual.RunGeometry.steps M P full q.1:=by dsimp only [s];rw [ej]
  let a:=if p.back then (s j).val-2-q.2.val else q.2.val
  have lim:=q.2.isLt;have max3:=(s j).isLt
  have range : a+2≤(s j).val:=by dsimp only [a];split <;> omega
  let w : Code:=⟨s,some (j,⟨a,by omega⟩)⟩
  refine ⟨w,fun i=>by dsimp only [advance,w,s];exact congrArg (B18.Planar.B18Actual.RunGeometry.steps M P full) (labels i),?_,sum,by simp [w,one],?_⟩
  · intro i
    have wk:=one_width M P full unique (E i)
    have same : E i=q.1 ↔ i=j:=⟨fun h=>E.injective (h.trans ej.symm),fun h=>h.symm ▸ ej⟩
    simp only [same] at wk
    change B18.Planar.B18Actual.RunGeometry.steps M P full (E i)-(if i=j then 1 else 0)=_
    rw [wk,labels];omega
  · intro t u mark
    obtain ⟨jt,au⟩:=Prod.mk.inj (Option.some.inj mark)
    subst t;subst u
    exact ⟨range,q,unique,((labels j).symm.trans ej).symm,rfl⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open B15.PositiveCells.ShellFan (index width last_serial)
open Fin.NatCast
open scoped BigOperators

def walked (w : Code) (n : ℕ) : Fin 17 := ((∑k∈Finset.range n,advance w (k:Rim) : ℕ):Fin 17)

theorem walked_next (w : Code) (n : ℕ) :
    walked w (n+1)=walked w n+(advance w (n:Rim):Fin 17):=by simp only [walked,Finset.sum_range_succ,Nat.cast_add]

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (p : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement)
variable (full : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem path_cast (a : Fin M.diagram.B) (k : ℕ) :
    (path D a k).cast hb=a.cast hb+(k:Fin 17):=by
  apply Fin.ext
  simp only [Fin.val_cast,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Fin.val_natCast,hb,Nat.add_mod_mod]

def entry (j : Rim) : Fin 17 :=
  (if p.back then index M P (receiver hk p j) else B18.Planar.B18Actual.RunGeometry.first M P (receiver hk p j)).cast hb

def exitAt (j : Rim) : Fin 17 :=
  (if p.back then B18.Planar.B18Actual.RunGeometry.first M P (receiver hk p j) else index M P (receiver hk p j)).cast hb

theorem next_entry (j : Rim) : entry M P hk hb p (j+1)=exitAt M P hk hb p j:=by
  have pos (v : Rim) := rim_step M P hk v
  cases b:p.back
  · have step : p.site (j+1)=p.site j+1:=by simp [ElevenCatalog.Placement.site,b,add_assoc]
    have e : receiver hk p (j+1)=finRotate P.size (receiver hk p j):=by rw [receiver,step,pos];rfl
    simp only [entry,exitAt,b,Bool.false_eq_true,ite_false,B18.Planar.B18Actual.RunGeometry.first,e,previous,Equiv.symm_apply_apply]
  · have step : p.site (j+1)+1=p.site j:=by simp only [ElevenCatalog.Placement.site,b,ite_true];abel
    have e : receiver hk p j=finRotate P.size (receiver hk p (j+1)):=by rw [receiver,←step,pos];rfl
    simp only [entry,exitAt,b,ite_true,B18.Planar.B18Actual.RunGeometry.first,e,previous,Equiv.symm_apply_apply]

theorem support_index (j : Rim) :
    (index M P ((portEquiv p j).cast hk.symm)).cast hb=exitAt M P hk hb p j:=by
  cases b:p.back
  · simp [portEquiv,exitAt,receiver,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.site_equiv,b]
  · rw [←next_entry]
    simp [portEquiv,entry,receiver,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.site_equiv,b]

def shift (j : Fin 17) : Fin 17 :=
  if p.back then entry M P hk hb p 0-j else entry M P hk hb p 0+j

def owner (j : Fin 17) := M.diagram.boundary.owner ((shift M P hk hb p j).cast hb.symm)

theorem serial_cast (few : ears D≤1) (i : Fin P.size) (t : ℕ) (le : t≤width M P full i) :
    (Classification.EighteenFan.OuterPairs.site M P full i ⟨t,by
      have h:=B15.PositiveCells.ShellFan.length_three M P full i
      unfold width at le;omega⟩).cast hb=
      (B18.Planar.B18Actual.RunGeometry.first M P i).cast hb+(B18.Planar.B18Actual.RunGeometry.offset M P full i t:Fin 17):=by
  rw [B18.Planar.B18Actual.RunGeometry.serial_at M P full few i t le,path_cast]

theorem end_cast (few : ears D≤1) (i : Fin P.size) :
    (index M P i).cast hb=(B18.Planar.B18Actual.RunGeometry.first M P i).cast hb+(B18.Planar.B18Actual.RunGeometry.steps M P full i:Fin 17):=by
  have h:=serial_cast M P hb full few i _ le_rfl
  change (B15.PositiveCells.ShellFan.serial M P full i ⟨width M P full i,_⟩).cast hb=_ at h
  rwa [last_serial] at h

theorem align (w : Code) (sync : Synchronized M P hk p full w) (few : ears D≤1) (n : ℕ) :
    shift M P hk hb p (walked w n)=entry M P hk hb p (n:Rim):=by
  induction n with
  | zero=>simp [shift,walked]
  | succ n ih=>
    let j:Rim:=(n:Rim)
    have relation:=end_cast M P hb full few (receiver hk p j)
    rw [←sync.steps j] at relation
    rw [Nat.cast_succ,walked_next,next_entry]
    cases b:p.back
    · simp only [shift,exitAt,b,Bool.false_eq_true,ite_false] at ih ⊢
      dsimp only [j] at relation
      change _=(index M P (receiver hk p ↑n)).cast hb
      rw [relation,←add_assoc,ih]
      simp only [entry,b,Bool.false_eq_true,ite_false]
    · simp only [shift,exitAt,b,ite_true] at ih ⊢
      change _=(B18.Planar.B18Actual.RunGeometry.first M P (receiver hk p j)).cast hb
      have openAt : entry M P hk hb p j=(index M P (receiver hk p j)).cast hb:=by simp [entry,b]
      change entry M P hk hb p 0-walked w n=entry M P hk hb p j at ih
      rw [openAt,relation] at ih
      calc _=(entry M P hk hb p 0-walked w n)-(advance w j:Fin 17):=by abel
           _=_:=by rw [ih];abel

theorem collar_owner (w : Code) (sync : Synchronized M P hk p full w) (few : ears D≤1) (j : Rim) :
    owner M P hk hb p (walked w (j.val+1))=P.support ((portEquiv p j).cast hk.symm):=by
  rw [owner,align M P hk hb p full w sync few,Nat.cast_succ,Fin.cast_val_eq_self,next_entry,←support_index]
  simp only [Fin.cast_cast,Fin.cast_refl]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock Classification.EighteenFan.OuterPairs
open B15.PositiveCells.ShellFan (width)
open Fin.NatCast
open scoped BigOperators

def edgeOffset (w : Code) (j : Rim) (n : ℕ) :=
  match w.ear with
  | none=>n
  | some (t,a)=>n+(if j=t ∧ a.val<n then 1 else 0)

def nativeSlot (back : Bool) (s n : ℕ) := if back then s-n else n

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (p : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement) (full : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem plain_offset (i : Fin P.size) (n : ℕ) (fit : n≤width M P full i)
    (tick : ∀a : Fin (width M P full i),jump M P full i a=1) :
    B18.Planar.B18Actual.RunGeometry.offset M P full i n=n:=by
  unfold B18.Planar.B18Actual.RunGeometry.offset
  rw [Finset.sum_congr rfl (g:=fun _=>1) (fun k h=>by
    have ok : k<width M P full i:=(Finset.mem_range.mp h).trans_le fit
    exact (dite_eq_left ok).trans (tick ⟨k,ok⟩))]
  simp

theorem single_offset (q : Port M P full) (unique : B18.Planar.B18Actual.RunGeometry.marked M P full={q})
    (i : Fin P.size) (n : ℕ) (fit : n≤width M P full i) :
    B18.Planar.B18Actual.RunGeometry.offset M P full i n=n+(if i=q.1 ∧ q.2.val<n then 1 else 0):=by
  have marked (a : Port M P full) : jump M P full a.1 a.2=2 ↔ a=q:=by
    rw [←Finset.mem_singleton (a:=q),←unique];simp [B18.Planar.B18Actual.RunGeometry.marked]
  have one (a : Port M P full) (ne : a≠q) : jump M P full a.1 a.2=1:=by
    have no:=mt (marked a).mp ne
    by_cases hc : right M P full a.1 a.2=N M.diagram (left M P full a.1 a.2) <;> simp [jump,hc] at no ⊢
  rcases q with ⟨k,t⟩
  by_cases e:i=k
  · subst k
    have tick (j : Fin (width M P full i)) : jump M P full i j=1+(if j.val=t.val then 1 else 0):=by
      by_cases eq:j.val=t.val
      · have hjt : j=t:=Fin.ext eq
        subst hjt
        simp [(marked ⟨i,j⟩).mpr rfl]
      · have ne : (⟨i,j⟩:Port M P full)≠⟨i,t⟩:=by
          intro h
          have h':j=t:=by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
          exact eq (congrArg Fin.val h')
        rw [ite_eq_right eq,add_zero];exact one ⟨i,j⟩ ne
    unfold B18.Planar.B18Actual.RunGeometry.offset
    have hcong : ∑ j∈Finset.range n,B18.Planar.B18Actual.RunGeometry.cost M P full i j=
        ∑ j∈Finset.range n,(1+(if j=t.val then 1 else 0)):=
      Finset.sum_congr rfl fun j h=>by
        have ok:=(Finset.mem_range.mp h).trans_le fit
        exact (dite_eq_left ok).trans (tick ⟨j,ok⟩)
    rw [hcong,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq',Finset.mem_range]
  · have all (j : Fin (width M P full i)) : jump M P full i j=1:=
      one ⟨i,j⟩ (fun h=>e (congrArg Sigma.fst h))
    simpa [e] using plain_offset M P full i n fit all

theorem read_offset {w : Code} (sync : Synchronized M P hk p full w) (j : Rim)
    (n : ℕ) (fit : n≤widthAt w j) :
    let s:=receiver hk p j
    let k:=nativeSlot p.back (widthAt w j) n
    let h:=B18.Planar.B18Actual.RunGeometry.offset M P full s k
    if p.back then h+edgeOffset w j n=advance w j else h=edgeOffset w j n:=by
  let s:=receiver hk p j
  let k:=nativeSlot p.back (widthAt w j) n
  have kfit : k≤width M P full s:=by rw [←sync.widths];dsimp [k,nativeSlot];split <;> omega
  have wide:=sync.widths j
  have size:=sync.steps j
  cases eq:w.ear with
  | none=>
    have no : ears D=0:=by simpa only [eq,Option.isSome_none,Bool.toNat_false] using sync.flag.symm
    have len : widthAt w j=advance w j:=by simp [widthAt,fee,eq]
    have off:=plain_offset M P full s k kfit (no_jump M P full no s)
    change if p.back then B18.Planar.B18Actual.RunGeometry.offset M P full s k+edgeOffset w j n=advance w j
      else B18.Planar.B18Actual.RunGeometry.offset M P full s k=edgeOffset w j n
    simp only [edgeOffset,eq]
    cases b:p.back
    · simp only [b,Bool.false_eq_true,↓reduceIte,k,nativeSlot] at off ⊢;omega
    · simp only [b,↓reduceIte,k,nativeSlot] at off ⊢;omega
  | some m=>
    obtain ⟨t,a⟩:=m
    obtain ⟨room,q,unique,loc,offset⟩:=sync.location t a eq
    have off:=single_offset M P full q unique s k kfit
    have relate : s=q.1 ↔ j=t:=by
      change receiver hk p j=q.1 ↔ _
      rw [loc,←order_apply hk p j,←order_apply hk p t];exact (rimOrder hk p).injective.eq_iff
    simp only [relate] at off
    by_cases same:j=t
    · subst t
      have pfit : q.2.val<widthAt w j:=q.2.isLt.trans_eq ((congrArg (width M P full) loc).trans (sync.widths j).symm)
      have len : widthAt w j=advance w j-1:=by simp [widthAt,fee,eq]
      have max:=room
      cases b:p.back
      · simp only [edgeOffset,eq,b,Bool.false_eq_true,↓reduceIte,true_and] at offset ⊢
        simp only [s,k,nativeSlot,b,Bool.false_eq_true,↓reduceIte,true_and] at off ⊢
        split_ifs at off ⊢ <;> omega
      · simp only [edgeOffset,eq,b,↓reduceIte,true_and] at offset ⊢
        simp only [s,k,nativeSlot,b,↓reduceIte,true_and] at off ⊢
        split_ifs at off ⊢ <;> omega
    · have len : widthAt w j=advance w j:=by simp [widthAt,fee,eq,same]
      simp only [same,false_and,↓reduceIte,add_zero] at off
      cases b:p.back
      · simp only [edgeOffset,eq,Bool.false_eq_true,↓reduceIte,same,false_and,add_zero]
        simp only [s,k,nativeSlot,b,Bool.false_eq_true,↓reduceIte] at off ⊢;omega
      · simp only [edgeOffset,eq,↓reduceIte,same,false_and,add_zero]
        simp only [s,k,nativeSlot,b,↓reduceIte] at off ⊢;omega

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord

