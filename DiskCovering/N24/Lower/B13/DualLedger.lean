module

public import DiskCovering.N24.Lower.B13.DualShapes
public import DiskCovering.N24.Lower.B13.DualData
public import DiskCovering.N24.Lower.B13.PairPacket
public import DiskCovering.N24.Lower.Exact.Kernels.Triangles.Catalog
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N24.Lower.B13.DualShapes
meta import DiskCovering.N24.Lower.B13.DualData
meta import DiskCovering.N24.Lower.B13.PairPacket
meta import DiskCovering.N24.Lower.Exact.Kernels.Triangles.Catalog

@[expose] public section

namespace DiskCovering.N24.Lower.B13.DualLedger
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N24.Lower.B13.OriginalTriangle Exact.Certificate.CompactStream
open scoped BigOperators Classical

theorem triangle_size : DiskCovering.N24.Lower.Exact.Kernels.Triangles.table.val.size=1936 := by native_decide

def triangle (i : Fin 1936) : DiskCovering.N24.Lower.Exact.Kernels.TrianglePacket.Keyed :=
  DiskCovering.N24.Lower.Exact.Kernels.Triangles.table.val.get (i.cast triangle_size.symm)

theorem triangle_ok (i : Fin 1936) : (triangle i).proof.check=true :=
  DiskCovering.N24.Lower.Exact.Kernels.Triangles.table.property (i.cast triangle_size.symm)

inductive Ticket where
  | single (f : Fin 33) (t : Fin 1936)
  | pair (f g : Fin 33) (i : Fin 5)

structure Model where
  source : ℕ
  weights : List ℕ
  vertices : List (Fin 24)
  tickets : List Ticket

def readFin (n : ℕ) : Reader (Fin n) := fun c => do
  let (i,c) ← readNat c
  if h : i<n then return (⟨i,h⟩,c) else none

def readTicket : Reader Ticket := fun c => do
  let (t,c) ← readNat c
  let (f,c) ← readFin 33 c
  match t with
  | 0 =>
    let (j,c) ← readFin 1936 c
    return (.single f j,c)
  | 1 =>
    let (g,c) ← readFin 33 c
    let (p,c) ← readFin 5 c
    return (.pair f g p,c)
  | _ => none

def readModel : Reader Model := fun c => do
  let (i,c) ← readNat c
  let (p,c) ← readMany readNat 11 c
  let (v,c) ← readMany (readFin 24) 99 c
  let (ts,c) ← readList readTicket c
  return (⟨i,p,v,ts⟩,c)

def rows := (parse DiskCovering.N24.Lower.B13.DualData.data (readList readModel)).getD []
theorem count : rows.length=14 := by native_decide
def model (j : Fin 14) := rows.get (j.cast count.symm)
def label (j : Fin 14) (f : Fin 33) (k : Fin 3) := (model j).vertices.getD (3*f.val+k.val) 0
def weight (j : Fin 14) (v : Fin 11) : ℚ := ((model j).weights.getD v.val 0:ℚ)/10^6
def price (j : Fin 14) (v : Fin 24) : ℚ :=
  if h : 13≤v.val then weight j ⟨v.val-13,by have := v.isLt; omega⟩ else 0

/-- All three printed corners, including the two paired faces whose order
is specified by their common edge, identify the frozen canonical face. -/
theorem labels_face : ∀ (j : Fin 14) (f : Fin 33),
    {label j f 0,label j f 1,label j f 2}=DiskCovering.N24.Lower.B13.DualShapes.fullFace j f := by native_decide

theorem labels_injective : ∀ (j : Fin 14) (f : Fin 33),Function.Injective (label j f) := by
  change ∀ (j : Fin 14) (f : Fin 33) (k l : Fin 3),label j f k=label j f l → k=l
  native_decide

def Ticket.members : Ticket → List (Fin 33)
  | .single f _ => [f]
  | .pair f g _ => [f,g]

def Ticket.ceiling : Ticket → ℚ
  | .single _ i => (triangle i).proof.upper
  | .pair _ _ i => (DiskCovering.N24.Lower.B13.PairPacket.row i).upper

def Ticket.check (j : Fin 14) : Ticket → Bool
  | .single f t =>
    let C := (triangle t).proof
    decide ((triangle t).family=2 ∧ (triangle t).source=(model j).source ∧
      (triangle t).cornerIndex=f.val ∧ C.a.price=price j (label j f 0) ∧
      C.b.price=price j (label j f 1) ∧ C.c.price=price j (label j f 2))
  | .pair f g i =>
    let P := DiskCovering.N24.Lower.B13.PairPacket.row i
    decide (P.source=(model j).source ∧ label j f 0=label j g 0 ∧ label j f 1=label j g 1 ∧
      13≤(label j f 0).val ∧ 13≤(label j f 1).val ∧
      P.p=price j (label j f 0) ∧ P.q=price j (label j f 1) ∧
      P.u=price j (label j f 2) ∧ P.w=price j (label j g 2))

def piFloor : ℚ := 3141592653589793/10^15

def check (j : Fin 14) : Bool :=
  let ts := (model j).tickets
  ts.all (Ticket.check j) && decide ((ts.flatMap Ticket.members).Perm (List.ofFn (id : Fin 33→Fin 33)) ∧
    (model j).source=DiskCovering.N24.Lower.B13.DualShapes.source j ∧
    (ts.map Ticket.ceiling).sum-2*piFloor*(∑ v,weight j v)<42219/1000)

theorem checked : ∀ j : Fin 14,check j=true := by native_decide

noncomputable section

/-- The zero-priced owners can be matched differently on different faces.
All eleven paid sites keep their actual identity across the whole disk. -/
structure Realization {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (j : Fin 14) where
  face : Fin 33 ≃ VoronoiFace D.center
  inner : Fin 11 ↪ Fin D.m
  interior : ∀ i,inner i∉unitBoundaryCells D.center
  slot : Fin 33 → Fin 3 → Fin D.m
  slot_injective : ∀ i,Function.Injective (slot i)
  carrier : ∀ i,(face i).val={slot i 0,slot i 1,slot i 2}
  bind : ∀ i k t,inner t=slot i k ↔ label j i k=Fin.natAdd 13 t

def freeSlots (j : Fin 14) (q : Fin 33) :=
  Finset.univ.filter (fun k : Fin 3 => (label j q k).val<13)

theorem free_count : ∀ (j : Fin 14) (q : Fin 33),
    (freeSlots j q).card+(DiskCovering.N24.Lower.B13.DualShapes.tag j q).card=3 := by native_decide

theorem tags_slot : ∀ (j : Fin 14) (q : Fin 33) (k : Fin 3) (v : Fin 11),
    label j q k=Fin.natAdd 13 v → v∈DiskCovering.N24.Lower.B13.DualShapes.tag j q := by native_decide

/-- For each zero-price face corner take a bijection of the remaining
finite sets. Fixed interior sites are inserted first, so pair identities
are preserved even when different outer faces use independent bijections. -/
def of_tags {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (j : Fin 14)
    (e : Fin 33 ≃ VoronoiFace D.center) (inner : Fin 11 ↪ Fin D.m)
    (hi : ∀ v,inner v∉unitBoundaryCells D.center)
    (matchTags : ∀ q v,inner v∈(e q).val ↔ v∈DiskCovering.N24.Lower.B13.DualShapes.tag j q) : Realization D j := by
  classical
  let paid (q : Fin 33) := (DiskCovering.N24.Lower.B13.DualShapes.tag j q).image inner
  let free (q : Fin 33) := (e q).val \ paid q
  have sub (q) : paid q⊆(e q).val := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact (matchTags q v).mpr hv
  have count (q) : (free q).card=(freeSlots j q).card := by
    have h := Finset.card_sdiff_add_card_eq_card (sub q)
    have c := free_count j q
    dsimp only [paid] at h
    rw [Finset.card_image_of_injective _ inner.injective,(e q).card] at h
    change (free q).card+(DiskCovering.N24.Lower.B13.DualShapes.tag j q).card=3 at h
    omega
  let bij (q) : ↥(freeSlots j q) ≃ ↥(free q) :=
    (freeSlots j q).equivFin.trans (Finset.equivFinOfCardEq (count q)).symm
  let slot (q : Fin 33) (k : Fin 3) : Fin D.m :=
    if h : k∈freeSlots j q then (bij q ⟨k,h⟩).val
    else inner ⟨(label j q k).val-13,by have := (label j q k).isLt; omega⟩
  have small {q k} (h : k∈freeSlots j q) : (label j q k).val<13 := (Finset.mem_filter.mp h).2
  have large {q k} (h : k∉freeSlots j q) : 13≤(label j q k).val := by
    by_contra! less
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,less⟩)
  have real (q k) : slot q k∈(e q).val := by
    by_cases h : k∈freeSlots j q
    · simpa only [slot,dite_eq_left h] using (Finset.mem_sdiff.mp (bij q ⟨k,h⟩).property).1
    · let v : Fin 11 := ⟨(label j q k).val-13,by have := (label j q k).isLt; omega⟩
      have vEq : label j q k=Fin.natAdd 13 v := Fin.ext (by have := large h; change _=13+(_-13); omega)
      simpa only [slot,dite_eq_right h] using (matchTags q v).mpr (tags_slot j q k v vEq)
  have bind (q k t) : inner t=slot q k ↔ label j q k=Fin.natAdd 13 t := by
    by_cases h : k∈freeSlots j q
    · have no : inner t≠slot q k := by
        intro eq
        have incl := (matchTags q t).mp (by rw [eq]; exact real q k)
        have mem : slot q k∈paid q := Finset.mem_image.mpr ⟨t,incl,eq⟩
        dsimp only [slot] at mem
        rw [dite_eq_left h] at mem
        exact (Finset.mem_sdiff.mp (bij q ⟨k,h⟩).property).2 mem
      have noTag : label j q k≠Fin.natAdd 13 t := by
        intro eq
        have he := congrArg Fin.val eq
        have lt := small h
        change _=13+t.val at he
        omega
      simp [no,noTag]
    · let v : Fin 11 := ⟨(label j q k).val-13,by have := (label j q k).isLt; omega⟩
      have vEq : label j q k=Fin.natAdd 13 v := Fin.ext (by have := large h; change _=13+(_-13); omega)
      rw [show slot q k=inner v by simp [slot,h,v],vEq,inner.injective.eq_iff]
      constructor
      · intro eq; rw [eq]
      · intro eq; apply Fin.ext
        have hv := congrArg Fin.val eq
        change 13+v.val=13+t.val at hv
        omega
  have inj (q) : Function.Injective (slot q) := by
    intro k l eq
    have high (k l : Fin 3) (hk : k∉freeSlots j q) (eq : slot q k=slot q l) : k=l := by
      let v : Fin 11 := ⟨(label j q k).val-13,by have := (label j q k).isLt; omega⟩
      have tag : label j q k=Fin.natAdd 13 v := Fin.ext (by have := large hk; change _=13+(_-13); omega)
      have ot := (bind q l v).mp (((bind q k v).mpr tag).trans eq)
      exact labels_injective j q (tag.trans ot.symm)
    by_cases hk : k∈freeSlots j q
    · by_cases hl : l∈freeSlots j q
      · simp only [slot,hk,hl,dite_eq_left] at eq
        exact congrArg Subtype.val ((bij q).injective (Subtype.ext eq))
      · exact (high l k hl eq.symm).symm
    · exact high k l hk eq
  refine ⟨e,inner,hi,slot,inj,?_,bind⟩
  intro q
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact real _ _
  · rw [(e q).card]
    simp [(inj q).ne (by decide : (0:Fin 3)≠1),(inj q).ne (by decide : (0:Fin 3)≠2),
      (inj q).ne (by decide : (1:Fin 3)≠2)]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (j : Fin 14) (X : Realization D j)

def cost (i : Fin 33) : ℝ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (X.face i)/D.rho^2 +
  ∑ k : Fin 3,(price j (label j i k):ℝ)*corner (X.face i) (X.slot i k)

private theorem same_paid {a b : Fin 33} {k : Fin 3} (h : label j a k=label j b k)
    (p : 13≤(label j a k).val) : X.slot a k=X.slot b k := by
  let t : Fin 11 := ⟨(label j a k).val-13,by have := (label j a k).isLt; omega⟩
  have e : label j a k=Fin.natAdd 13 t := Fin.ext (by change _=13+((label j a k).val-13); omega)
  exact ((X.bind a k t).mpr e).symm.trans ((X.bind b k t).mpr (h.symm.trans e))

private theorem payment (hρ : 0<D.rho) (t : Ticket) (ok : t.check j=true) :
    (t.members.map (cost D j X)).sum≤(t.ceiling:ℝ) := by
  have diff (i : Fin 33) (a b : Fin 3) (h : a≠b) := (X.slot_injective i).ne h
  cases t with
  | single f i =>
    obtain ⟨_,_,_,p,q,u⟩ := of_decide_eq_true ok
    have h := DiskCovering.N24.Lower.B13.OriginalTriangle.certificate D.normalizedCover hρ (X.carrier f)
      (diff f 0 1 (by decide)) (diff f 0 2 (by decide)) (diff f 1 2 (by decide))
      (triangle i).proof (triangle_ok i)
    rw [p,q,u] at h
    simpa [Ticket.members,Ticket.ceiling,cost,Fin.sum_univ_succ,add_assoc] using h
  | pair f g i =>
    obtain ⟨_,a,b,pa,pb,p,q,u,w⟩ := of_decide_eq_true ok
    have xa := same_paid D j X a pa
    have xb := same_paid D j X b pb
    have G := X.carrier g
    rw [←xa,←xb] at G
    have h := DiskCovering.N24.Lower.B13.PairPacket.row_sound i D.normalizedCover hρ le_rfl (X.carrier f) G
      (diff f 0 1 (by decide)) (diff f 0 2 (by decide)) (diff f 1 2 (by decide))
      (by rw [xa]; exact diff g 0 2 (by decide)) (by rw [xb]; exact diff g 1 2 (by decide))
    rw [p,q,u,w] at h
    simpa [Ticket.members,Ticket.ceiling,cost,a,b,xa,xb,Fin.sum_univ_succ,add_assoc] using h

private theorem local_charge (i : Fin 33) (k : Fin 3) :
    (price j (label j i k):ℝ)*corner (X.face i) (X.slot i k)=
      ∑ v : Fin 11,if X.inner v=X.slot i k then (weight j v:ℝ)*corner (X.face i) (X.slot i k) else 0 := by
  by_cases p : 13≤(label j i k).val
  · let u : Fin 11 := ⟨(label j i k).val-13,by have := (label j i k).isLt; omega⟩
    have e : label j i k = Fin.natAdd 13 u := Fin.ext (by change _=13+((label j i k).val-13); omega)
    have v : X.inner u=X.slot i k := (X.bind i k u).mpr e
    simp only [price,dite_eq_left p]
    rw [Finset.sum_eq_single u]
    · rw [ite_eq_left v]
    · intro b _ hb
      rw [ite_eq_right (fun w=>hb (X.inner.injective (w.trans v.symm)))]
    · simp
  · have no (v : Fin 11) : X.inner v≠X.slot i k := by
      intro e
      have hh := congrArg Fin.val ((X.bind i k v).mp e)
      change (label j i k).val=13+v.val at hh
      omega
    simp [price,p,no]

private theorem total_charge (i : Fin 33) :
    cost D j X i=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (X.face i)/D.rho^2+
      ∑ v : Fin 11,(weight j v:ℝ)*corner (X.face i) (X.inner v) := by
  unfold cost
  simp_rw [local_charge D j X]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hit : ∃ k,X.inner v=X.slot i k
  · obtain ⟨k,ek⟩ := hit
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left ek,ek]
    · intro b _ hb
      rw [ite_eq_right (fun h=>hb (X.slot_injective i (h.symm.trans ek)))]
    · simp
  · have non : X.inner v∉(X.face i).val := by
      rw [X.carrier]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (a|a|a)
      · exact hit ⟨0,a⟩
      · exact hit ⟨1,a⟩
      · exact hit ⟨2,a⟩
    push Not at hit
    simp [hit,corner,dite_eq_right non]

private theorem pay_all (hρ : 0<D.rho) (ts : List Ticket) (ok : ts.all (Ticket.check j)=true) :
    ((ts.flatMap Ticket.members).map (cost D j X)).sum ≤ ((ts.map Ticket.ceiling).sum:ℚ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have both : t.check j=true ∧ ts.all (Ticket.check j)=true := by
      simpa only [List.all_cons,Bool.and_eq_true] using ok
    obtain ⟨ht,hr⟩ := both
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Rat.cast_add]
    exact add_le_add (payment D j X hρ t ht) (ih hr)

include j X in
/-- Every original 33-face budget is paid once. The paid corners cancel
over the eleven complete original stars, regardless of which zero-priced
outer label appears on each face. -/
theorem model_bound (hρ : 0<D.rho) :
    (∑ f : VoronoiFace D.center,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/D.rho^2)<42219/1000 := by
  have ok := checked j
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨each,perm,_,bound⟩ := ok
  have pay := pay_all D j X hρ (model j).tickets each
  have eq := (perm.map (cost D j X)).sum_eq
  rw [List.map_ofFn,List.sum_ofFn] at eq
  rw [eq] at pay
  change (∑ i : Fin 33, cost D j X i) ≤ _ at pay
  simp_rw [total_charge D j X] at pay
  rw [Finset.sum_add_distrib] at pay
  have areas := Equiv.sum_comp X.face (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / D.rho^2)
  rw [areas] at pay
  have angles :
      (∑ i : Fin 33,∑ v : Fin 11,(weight j v:ℝ)*corner (X.face i) (X.inner v))=
       2*Real.pi*∑ v : Fin 11,(weight j v:ℝ) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [←Finset.mul_sum]
    have corners := Equiv.sum_comp X.face (fun f => corner f (X.inner v))
    rw [corners, DiskCovering.N24.Lower.B13.OriginalTriangle.sum_star D.normalizedCover (X.interior v), mul_comm]
  rw [angles] at pay
  have floor : (piFloor:ℝ)≤Real.pi := by norm_num [piFloor]; linarith only [Real.pi_gt_d20]
  have non : 0≤∑ v : Fin 11,(weight j v:ℝ) := Finset.sum_nonneg (fun v _ =>by dsimp [weight]; positivity)
  have pi := mul_le_mul_of_nonneg_right floor non
  have b : ((List.map Ticket.ceiling (model j).tickets).sum:ℝ)-
      2*(piFloor:ℝ)*(∑ v : Fin 11,(weight j v:ℝ))<42219/1000 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr bound
    push_cast at h
    rw [Rat.cast_list_sum]
    exact h
  linarith only [pay,pi,b]

end
end DiskCovering.N24.Lower.B13.DualLedger
