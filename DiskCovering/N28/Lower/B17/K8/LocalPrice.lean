module

public import DiskCovering.N28.Lower.B17.K8.Local

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightLocal
open Root (upperRadius)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open DiskCovering.N28.Lower.B17.K8.EightPatch DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock

def shift (dss : Bool) (a : Site) := siteAt (42+(a.val-bound dss))
def inheritedLeg (dss : Bool) (a c : Site) : Bool :=
  decide (c.val<42 ∧ ((a.val<17 ∧ Classification.AnnularRodRows.rod 17 goalDigit a c) ∨
    (bound dss≤a.val ∧ a.val<bound dss+25 ∧ Classification.AnnularRodRows.rod 17 goalDigit (shift dss a) c)))

def localLeg (dss : Bool) (k : Fin 8) (a c : Site) : Bool :=
  (List.finRange (count dss)).any fun j=>decide (a.val=bound dss+25+j.val) &&
    (triangle dss k j).any (fun v=>decide (c.val=v.id))

def shape (dss : Bool) (k : Fin 8) : Charge → Bool
  | .rod a c _ l => decide (l=1) && (inheritedLeg dss a c || localLeg dss k a c)
  | q=>DiskCovering.N28.Lower.B17.K8.EightAnnulus.test goalDigit q

def checkBlock {ks} (b : Block ks) := b.rows.all (fun r=>
  [false,true].all (fun dss=>(List.finRange 8).all (fun k=>
    !(r.key==key dss k) || r.charges.all (shape dss k))))

theorem readBlock {ks} (b : Block ks) (ok : checkBlock b=true) (r : Row) (hr : r∈b.rows)
    (dss : Bool) (a : Fin 8) (id : r.key=key dss a): r.charges.all (shape dss a)=true :=by
  have row:=List.all_eq_true.mp ok r hr
  have bit:=List.all_eq_true.mp row dss (by cases dss <;> simp)
  simpa only [id,beq_self_eq_true,Bool.not_true,Bool.false_or] using List.all_eq_true.mp bit a (List.mem_finRange a)

open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C} {rev : Bool}
variable {S : Reading 8 A.rim.size rev} (O : Reading 17 C.count rev) {dss : Bool} {a : Fin 8}
variable (L : Local A S dss a)

def assignment (v : Site):Point:=
  if v.val<42 then Classification.AnnularRodRows.point A S O v
  else if v.val<bound dss then reflected rev (d L.z)
  else if v.val<bound dss+25 then Classification.AnnularRodRows.point A S O (shift dss v)
  else if h : v.val-(bound dss+25)<count dss then
    reflected rev (L.group ⟨v.val-(bound dss+25),h⟩).witness else (0,0)

private theorem low (i : Site) (h:i.val<42):assignment O L i=Classification.AnnularRodRows.point A S O i:=by simp [assignment,h]

private theorem at_leg (j : Fin (count dss)) (v : V) (h:v∈triangle dss a j) (c : Site) (id:c.val=v.id) :
    assignment O L c=reflected rev (d (label A S L.z v)) :=by
  cases v with
  | shell k =>
    have lim:c.val<42:=by change c.val=34+k.val at id; omega
    rw [low O L _ lim]
    have e : c = siteAt (34+k.val) := by
      apply Fin.ext
      change c.val = (34+k.val) % 86
      rw [id, Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [e]; exact Classification.AnnularRodRows.rim A S O (by decide) k
  | deep =>
    by_cases e : dss = true
    · change c.val = 42 at id
      have below : 42 < bound dss := by simp [bound, e]
      simp only [assignment, id, label, lt_self_iff_false, ite_false, ite_eq_left below]
    · have no : dss = false := Bool.eq_false_iff.mpr e
      simp [triangle, no] at h

private theorem at_witness (j : Fin (count dss)) (i : Site) (id:i.val=bound dss+25+j.val) :
    assignment O L i=reflected rev (L.group j).witness :=by
  have b : 42≤bound dss:=by cases dss <;> decide
  have start : ¬i.val<42:=by omega
  have before : ¬i.val<bound dss:=by omega
  have after : ¬i.val<bound dss+25:=by omega
  have diff:i.val-(bound dss+25)=j.val:=by omega
  simp [assignment,start,before,after,diff,j.isLt]

private theorem original_leg (g : (fun i=>A.advance (S.map i))=goalDigit) (H : Faces A S O)
    (hn : NormalizedCover d upperRadius) (b c : Site) (fit : inheritedLeg dss b c=true ∨ localLeg dss a b c=true) :
    sqDist (assignment O L b) (assignment O L c)≤upperRadius^2 :=by
  rcases fit with old|ext
  · obtain ⟨small,head|rest⟩:=of_decide_eq_true old
    · obtain ⟨hb,rod⟩:=head
      rw [low O L b (by omega),low O L c small]
      exact Classification.AnnularRodRows.leg A S O H hn b c (g.symm ▸ rod)
    · obtain ⟨lo,hi,rod⟩:=rest
      have bb : 42≤bound dss:=by cases dss <;> decide
      have eq : assignment O L b=Classification.AnnularRodRows.point A S O (shift dss b):=by
        simp [assignment,show ¬b.val<42 by omega,not_lt.mpr lo,hi]
      rw [eq,low O L c small]
      exact Classification.AnnularRodRows.leg A S O H hn _ _ (g.symm ▸ rod)
  · obtain ⟨j,_,x⟩:=List.any_eq_true.mp ext
    obtain ⟨id,whereV⟩:=Bool.and_eq_true_iff.mp x
    obtain ⟨v,hv,y⟩:=List.any_eq_true.mp whereV
    rw [at_witness O L j b (of_decide_eq_true id),at_leg O L j v hv c (of_decide_eq_true y),reflected_distance]
    exact cell_distance_le hn.covering ((L.group j).witness_mem hn.no_three_collinear _ (L.read j v hv))

private def safe (as : List Arc):=as.all (fun e=>decide (e.i.val<42 ∧ e.j.val<42))
private theorem bounded : safe (cycle 0 17)=true ∧ safe (cycle 17 17)=true ∧ safe (cycle 34 8)=true :=by decide +kernel

private theorem keepArea (as : List Arc) (h:safe as=true) : area as (assignment O L)=area as (Classification.AnnularRodRows.point A S O) :=by
  unfold area; congr 2
  apply List.map_congr_left
  intro e he
  obtain ⟨a,b⟩:=of_decide_eq_true (List.all_eq_true.mp h e he)
  simp only [low O L _ a,low O L _ b]

private theorem keepOrder (as : List Arc) (h:safe as=true) :
    Ordered as (Classification.AnnularRodRows.point A S O) → Ordered as (assignment O L) :=by
  rintro ⟨g,hg,tot,edge⟩
  refine ⟨g,hg,tot,fun j=>?_⟩
  obtain ⟨x,y⟩:=of_decide_eq_true (List.all_eq_true.mp h as[j.val] (List.getElem_mem j.isLt))
  rw [low O L _ x,low O L _ y]
  exact edge j

theorem paid (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (H : Faces A S O) (g : (fun i=>A.advance (S.map i))=goalDigit)
    (q : Charge) (hq : shape dss a q=true) : q.Physical (assignment O L) :=by
  have base (q : Charge) (h:DiskCovering.N28.Lower.B17.K8.EightAnnulus.test goalDigit q=true) : q.Physical (Classification.AnnularRodRows.point A S O):=
    DiskCovering.N28.Lower.B17.K8.EightAnnulus.cost A S O H h17 h8 Q hu hn hp q (g.symm ▸ h)
  cases q with
  | rod b c w l =>
    obtain ⟨l1,test⟩:=Bool.and_eq_true_iff.mp hq
    obtain rfl:=of_decide_eq_true (p:=l=1) l1
    have radius : (U : ℝ) = upperRadius := rfl
    simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical, DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized, radius] using original_leg O L g H hn b c (Bool.or_eq_true_iff.mp test)
  | diagonal b w =>
    have eq:=base (.diagonal b w) hq
    have hi:b.val<17:=of_decide_eq_true hq
    change sqNorm (assignment O L b)=1
    rw [low O L b (by omega)]; exact eq
  | lowerArea as w c =>
    have eq:=base (.lowerArea as w c) hq
    have val:as=cycle 0 17:=of_decide_eq_true hq
    exact keepOrder O L as (val ▸ bounded.1) eq
  | upperArea as w c =>
    have eq:=base (.upperArea as w c) hq
    have val:=of_decide_eq_true (p:=(as=cycle 17 17 ∧ c=37*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-DiskCovering.N28.Lower.B17.K8.EightDeficit.debt) ∨
      (as=cycle 34 8 ∧ c=12*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-DiskCovering.N28.Lower.B17.K8.EightDeficit.debt)) hq
    have saf:safe as=true:=val.elim (fun h=>h.1 ▸ bounded.2.1) (fun h=>h.1 ▸ bounded.2.2)
    change area as (assignment O L)≤_
    rw [keepArea O L as saf]; exact eq
  | _ => simp [shape,DiskCovering.N28.Lower.B17.K8.EightAnnulus.test,Classification.AnnularRodRows.test] at hq

end
end DiskCovering.N28.Lower.B17.K8.EightLocal
