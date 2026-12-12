module

public import DiskCovering.N30.Lower.B15.PositiveCells.TableExits
meta import DiskCovering.N30.Lower.B15.PositiveCells.TableExits

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.HighLabels
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open B18.Terminal B16.Individual.Hermitian DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows

def triangles (r : DiskCovering.N30.Lower.B15.Annulus.Row) := band r.word++inside r.faces
def centerSlot (r : DiskCovering.N30.Lower.B15.Annulus.Row) (j : Site) : Bool :=
  decide (15≤j.val ∧ j.val<30+r.word.length ∨ r.faces≠[] ∧ 52≤j.val ∧ j.val<56)

def witnessSlot (r : DiskCovering.N30.Lower.B15.Annulus.Row) (j : Site) : Bool :=
  decide (30+r.word.length≤j.val ∧ j.val<30+r.word.length+(if full r.word then r.word.length else r.word.length-1) ∨
    r.faces≠[] ∧ 56≤j.val)

def triangleAt (r : DiskCovering.N30.Lower.B15.Annulus.Row) (j : Site) : Tri :=
  if j.val<56 then
    let i:=j.val-(30+r.word.length)
    (shell i,owner (countBefore r.word i+(r.word[i]?).getD 0),shell ((i+1)%r.word.length))
  else ((inside r.faces)[j.val-56]?).getD (0,0,0)

def vertices (t : Tri) : List Site := [t.1,t.2.1,t.2.2]

inductive Pattern where
  | pin (j : Fin 15) (outgoing : Bool)
  | leg (f x : Site)
  | cap (j : Fin 15) (x : Site)

def left (j : Fin 15) := owner j.val
def right (j : Fin 15) := owner (DiskCovering.N30.Lower.B15.Annulus.next j).val

def Pattern.vector : Pattern→Energy.Graph.IntegerGram.Vector 73
  | .pin j b=>diff (DiskCovering.N30.Lower.B15.Annulus.anchor j) (if b then right j else left j)
  | .leg f x=>diff f x
  | .cap j x=>[(DiskCovering.N30.Lower.B15.Annulus.anchor j,1),(x,1),(left j,-1),(right j,-1)]

def Pattern.valid (r : DiskCovering.N30.Lower.B15.Annulus.Row) : Pattern→Bool
  | .pin j _ => centerSlot r (left j) && centerSlot r (right j)
  | .leg f x => witnessSlot r f && centerSlot r x &&
      decide (triangleAt r f∈triangles r ∧ x∈vertices (triangleAt r f))
  | .cap j x => centerSlot r x && centerSlot r (left j) && centerSlot r (right j) &&
      decide ((left j,right j,x)∈triangles r ∧ x≠left j ∧ x≠right j)

def patterns (r : DiskCovering.N30.Lower.B15.Annulus.Row) : List Pattern :=
  (List.finRange 15).flatMap (fun j=>[.pin j false,.pin j true]) ++
  (List.finRange 73).flatMap (fun f=>if witnessSlot r f then
    (vertices (triangleAt r f)).map (Pattern.leg f) else []) ++
  (List.range r.word.length).flatMap (fun k=>
    (List.range ((r.word[k]?).getD 0)).map fun n=>
      Pattern.cap ⟨(countBefore r.word k+n)%15,Nat.mod_lt _ (by decide)⟩ (shell k))

def certified (r : DiskCovering.N30.Lower.B15.Annulus.Row) : Bool :=
  decide (r.word.length≤13 ∧ (r.faces≠[] → r.word.length=11)) &&
  (triangles r).all (fun t=>(vertices t).all (centerSlot r)) &&
  (patterns r).all (Pattern.valid r) &&
  r.rods.all (fun e=>(patterns r).any (fun p=>decide (p.vector=e.nodes)))

/-- Original lists of 129 rods: each one is an actual pin, a witness
of the face at that label, or the affine cap of an actual SOO face. -/
theorem all_labels : ∀ i : Fin 99,certified (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical=true := by native_decide

theorem annulus_labels : ∀ i : Fin 176,certified (DiskCovering.N30.Lower.B15.Annulus.entry i)=true := by native_decide

theorem labelled_rows (r : DiskCovering.N30.Lower.B15.Annulus.Row) (h : certified r=true) :
    (∀ t∈triangles r,∀ x∈vertices t,centerSlot r x=true) ∧
    ∀ e∈r.rods,∃ p : Pattern, p.vector=e.nodes ∧ p.valid r=true := by
  unfold certified at h
  obtain ⟨h₁,h₃⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨top,h₂⟩:=Bool.and_eq_true_iff.mp h₁
  obtain ⟨_,h₀⟩:=Bool.and_eq_true_iff.mp top
  refine ⟨fun t ht => List.all_eq_true.mp (List.all_eq_true.mp h₀ t ht),?_⟩
  intro e he
  obtain ⟨p,hp,eqn⟩:=List.any_eq_true.mp (List.all_eq_true.mp h₃ e he)
  exact ⟨p,of_decide_eq_true eqn,List.all_eq_true.mp h₂ p hp⟩

variable {ρ : ℝ} (M : StrictModel ρ)

/-- A physical occurrence has only a cyclic numbering, distinct names for
its 30 centers, and the original face membership of each listed triangle. -/
structure PlacementCore (r : DiskCovering.N30.Lower.B15.Annulus.Row) where
  reversed : Bool
  number : Fin 15≃Fin (original M).val.B
  center : Site→Fin (original M).val.m
  injective : Set.InjOn center {j | centerSlot r j=true}
  order : ∀ j,if reversed then (original M).val.boundary.next (number (DiskCovering.N30.Lower.B15.Annulus.next j))=number j
    else number (DiskCovering.N30.Lower.B15.Annulus.next j)=(original M).val.boundary.next (number j)
  owner : ∀ j,
    let a:=(original M).val.boundary.owner (number j)
    let b:=(original M).val.boundary.owner ((original M).val.boundary.next (number j))
    if reversed then center (right j)=a ∧ center (left j)=b
      else center (left j)=a ∧ center (right j)=b

structure Placement (r : DiskCovering.N30.Lower.B15.Annulus.Row) extends PlacementCore M r where
  faces : ∀ t∈triangles r,∃ f : (original M).val.Face, ∀ x∈vertices t, center x∈f.val

noncomputable section
variable {M} {r : DiskCovering.N30.Lower.B15.Annulus.Row} (P : Placement M r)

def name (j : Site) : DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows.N M :=
  if h : j.val<15 then .pin (P.number ⟨j.val,h⟩)
  else if h : witnessSlot r j=true ∧ triangleAt r j∈triangles r then
    .face ((P.faces _ h.2).choose)
  else .site (P.center j)

theorem center_name (ok : certified r=true) {j : Site} (hj : centerSlot r j=true) : name P j=.site (P.center j) := by
  unfold centerSlot at hj
  have c:=of_decide_eq_true hj
  change 15≤j.val ∧ j.val<30+r.word.length ∨ r.faces≠[] ∧ 52≤j.val ∧ j.val<56 at c
  unfold certified at ok
  have byte:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨small,central⟩:=of_decide_eq_true byte.1
  have h₀ : ¬j.val<15:=by omega
  have h₁ : witnessSlot r j≠true:=by
    intro yes
    unfold witnessSlot at yes
    have hx:=of_decide_eq_true yes
    change 30+r.word.length≤j.val ∧ j.val<30+r.word.length+(if full r.word then r.word.length else r.word.length-1) ∨
      r.faces≠[] ∧ 56≤j.val at hx
    rcases c with c|c
    · omega
    · have k:=central c.1
      split at hx <;> omega
  simp [name,h₀,h₁]

theorem anchor_name (j : Fin 15) : name P (DiskCovering.N30.Lower.B15.Annulus.anchor j)=.pin (P.number j) := by
  have h : (DiskCovering.N30.Lower.B15.Annulus.anchor j).val=j.val:=Nat.mod_eq_of_lt (by omega : j.val<73)
  simp [name,h,j.isLt]

private theorem witness_name {j : Site} (hw : witnessSlot r j=true) (hm : triangleAt r j∈triangles r) :
    name P j=.face ((P.faces _ hm).choose) := by
  have hw':=hw
  unfold witnessSlot at hw'
  have hc:=of_decide_eq_true hw'
  change 30+r.word.length≤j.val ∧ j.val<30+r.word.length+(if full r.word then r.word.length else r.word.length-1) ∨ r.faces≠[] ∧ 56≤j.val at hc
  have h₀ : ¬j.val<15:=by omega
  simp [name,h₀,hw,hm]

theorem original_triangles (ok : certified r=true) (t : Tri) (ht : t∈triangles r) :
    DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows.OriginalTriangle M (name P) t := by
  obtain ⟨f,mem⟩:=P.faces _ ht
  have all:= (labelled_rows r ok).1 t ht
  have ha : t.1∈vertices t := by simp [vertices]
  have hb : t.2.1∈vertices t := by simp [vertices]
  have hc : t.2.2∈vertices t := by simp [vertices]
  exact ⟨f,⟨_,mem _ ha⟩,⟨_,mem _ hb⟩,⟨_,mem _ hc⟩,center_name P ok (all _ ha),center_name P ok (all _ hb),center_name P ok (all _ hc)⟩

theorem original_patterns (ok : certified r=true) (p : Pattern) (fit : p.valid r=true) : RodAt M (name P) p.vector := by
  cases p with
  | pin j b =>
    obtain ⟨leftName,rightName⟩:=Bool.and_eq_true_iff.mp fit
    have hl:=center_name P ok leftName
    have hr:=center_name P ok rightName
    have h:=P.owner j
    cases trueDir : P.reversed <;> simp only [trueDir,Bool.false_eq_true,ite_false,ite_true] at h
    · cases b with
      | false => exact .owner (P.number j) false _ _ (anchor_name P j) (hl.trans (congrArg Name.site h.1))
      | true => exact .owner (P.number j) true _ _ (anchor_name P j) (hr.trans (congrArg Name.site h.2))
    · cases b with
      | false => exact .owner (P.number j) true _ _ (anchor_name P j) (hl.trans (congrArg Name.site h.2))
      | true => exact .owner (P.number j) false _ _ (anchor_name P j) (hr.trans (congrArg Name.site h.1))
  | leg f x =>
    obtain ⟨hw,hm⟩:=Bool.and_eq_true_iff.mp fit
    obtain ⟨fw,xc⟩:=Bool.and_eq_true_iff.mp hw
    obtain ⟨tf,xm⟩:=of_decide_eq_true hm
    let face:=(P.faces _ tf).choose
    exact .leg face ⟨_,(P.faces _ tf).choose_spec x xm⟩ _ _ (witness_name P fw tf) (center_name P ok xc)
  | cap j x =>
    obtain ⟨h₀,rest⟩:=Bool.and_eq_true_iff.mp fit
    obtain ⟨h₁,rc⟩:=Bool.and_eq_true_iff.mp h₀
    obtain ⟨xc,lc⟩:=Bool.and_eq_true_iff.mp h₁
    obtain ⟨ht,ne₁,ne₂⟩:=of_decide_eq_true rest
    obtain ⟨f,m⟩:=P.faces _ ht
    have mx:=m x (by simp [vertices])
    have ml:=m (left j) (by simp [vertices])
    have mr:=m (right j) (by simp [vertices])
    have neL : P.center x≠P.center (left j):=fun h=>ne₁ (P.injective xc lc h)
    have neR : P.center x≠P.center (right j):=fun h=>ne₂ (P.injective xc rc h)
    have hl:=center_name P ok lc
    have hr:=center_name P ok rc
    have owners:=P.owner j
    cases trueDir : P.reversed <;> simp only [trueDir,Bool.false_eq_true,ite_false,ite_true] at owners
    · obtain ⟨a,b⟩:=owners
      exact .cap (P.number j) f (P.center x) _ _ _ _ (anchor_name P j) (center_name P ok xc)
        (Or.inl ⟨hl.trans (congrArg Name.site a),hr.trans (congrArg Name.site b)⟩)
        (a ▸ ml) (b ▸ mr) mx (a ▸ neL) (b ▸ neR)
    · obtain ⟨a,b⟩:=owners
      exact .cap (P.number j) f (P.center x) _ _ _ _ (anchor_name P j) (center_name P ok xc)
        (Or.inr ⟨hr.trans (congrArg Name.site a),hl.trans (congrArg Name.site b)⟩)
        (a ▸ mr) (b ▸ ml) mx (a ▸ neR) (b ▸ neL)

def source (ok : certified r=true) : Source M r where
  name:=name P
  reversed:=P.reversed
  pins:=⟨P.number,anchor_name P,P.order⟩
  incidence:=by
    intro e he
    obtain ⟨p,eqn,hp⟩:=(labelled_rows r ok).2 e he
    rw [←eqn]
    exact original_patterns P ok p hp

variable (M)

/-- Every one of the 99 frozen combinatorial high-deep maps is excluded.
Only membership of the 43 original triangles and the cyclic boundary
labelling are requested, with both global orientations admitted. -/
theorem placement_excluded (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ}
    (H : Balanced (scaled M) w) (i : Fin 99) :
    ¬Nonempty (Placement M (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical) := by
  rintro ⟨P⟩
  let r:=(DiskCovering.N30.Lower.B15.HighDeep.entry i).physical
  have ok:=all_labels i
  exact high_excluded M hB H i (source P ok) (original_triangles P ok)

end
end DiskCovering.N30.Lower.B15.PositiveCells.HighLabels
