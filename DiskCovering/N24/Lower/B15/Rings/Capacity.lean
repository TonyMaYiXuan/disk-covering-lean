module

public import DiskCovering.N24.Lower.B15.Rings.OriginalPrices
public import DiskCovering.N24.Lower.B14.LeafBillSum
meta import DiskCovering.N24.Lower.B15.Rings.OriginalPrices
meta import DiskCovering.N24.Lower.B14.LeafBillSum

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Capacity
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14 DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B15.Rings.OriginalPrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def tag9 (j : ℕ) : Fin 9 := ⟨j%9,by omega⟩
def tag8 (j : ℕ) : Fin 8 := ⟨j%8,by omega⟩
def edge (q : Charge) : Fin 8 := tag8 (if (q.a+1)%8=q.b then q.a else q.b)
structure Item where
  primary : ℕ
  row : Charge
def items (g : Core) : List Item :=
  let cs:=(List.finRange 8).map (centralCharge g)
  (List.ofFn (fun j : Fin 8=>Item.mk j.val (centralCharge g j)))++
    (List.range 8).filterMap fun j=>
      let a:=min j ((j+1)%8)
      let b:=max j ((j+1)%8)
      if cs.any (fun q=>q.paired && q.a==a && q.b==b) then none else some ⟨8+j,⟨false,a,b,9⟩⟩
def Item.faces (p : Item) := p.primary::(if p.row.paired then [8+(edge p.row).val] else [])

def triple (g : Core) (j : Fin 8) : Finset (Fin 9) := {corner g j 0,corner g j 1,corner g j 2}
def pair (j : Fin 8) : Finset (Fin 9) := {Fin.castAdd 1 j,Fin.castAdd 1 (finRotate 8 j)}
def endpoints (q : Charge) : Finset (Fin 9) := {tag9 q.a,tag9 q.b}
def checked (g : Core) (p : Item) :=
  let q:=p.row
  decide (q.a<9 ∧ q.b<9 ∧ q.a≠q.b) &&
  if p.primary<8 then
    decide (q.c<9 ∧ q.a≠q.c ∧ q.b≠q.c ∧
      triple g (tag8 p.primary)={tag9 q.a,tag9 q.b,tag9 q.c}) &&
    (if q.paired then decide (q.a<8 ∧ q.b<8 ∧ pair (edge q)=endpoints q) else true)
  else decide (p.primary<16 ∧ q.paired=false ∧ q.c=9 ∧
      pair (tag8 (p.primary-8))=endpoints q)
local instance : DecidableEq Charge := fun x y =>
  decidable_of_iff (x.paired = y.paired ∧ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c) (by
    cases x
    cases y
    simp only [DiskCovering.N24.Lower.B15.Rings.Charge.mk.injEq])

private theorem book : ∀ g : Core,
    ((items g).flatMap Item.faces).mergeSort (·≤·)=List.range 16 ∧
    (items g).map Item.row=charges g ∧ (items g).all (checked g)=true ∧
    (List.ofFn (triple g)).Nodup ∧ ∀ j,(triple g j).card=3 := by native_decide

noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (L : Labels D C) (a : Action) (g : Core)

def central (v : Fin 9) := L.site (act a v)
private theorem act_inj (a : Action) : Function.Injective (act a) := by
  intro u v eq
  apply Fin.ext
  have w:=congrArg Fin.val eq
  have := u.isLt;have:=v.isLt
  by_cases su:u.val<8 <;> by_cases sv:v.val<8 <;> by_cases d:a.val<8 <;>
      simp only [act,su,sv,d,ite_true,ite_false] at w <;> omega

theorem inside (v : Fin 9) : central D C L a v∈interiorSites D.center :=
  originalBlock_subset C.root (Circle.CoreIncidence.site_mem D C L _)
theorem central_inj : Function.Injective (central D C L a) := L.site.injective.comp (act_inj a)

def rimIndex (j : Fin 8) := (edgePort a j).cast H.shells.symm
def rimFace (j : Fin 8) := C.rim.outsideFace (rimIndex D C H a j)
def guard (j : Fin 8) := C.rim.support (rimIndex D C H a j)

private theorem rim_shape (j : Fin 8) : (rimFace D C H a j).val=
    (pair j).image (central D C L a)∪{guard D C H a j} := by
  let m:=central D C L a
  have label (j : Fin 8) : m (Fin.castAdd 1 j)=C.rim.vertex ((sitePort a j).cast H.shells.symm) := by
    rw [show m (Fin.castAdd 1 j)=L.site (act a (Fin.castAdd 1 j)) from rfl, site_act, Circle.CoreLabels.shell_cast D C L H.shells]
  dsimp only [rimFace]
  rw [C.rim.outside_vertices]
  simp only [pair,Finset.image_insert,Finset.image_singleton,←show m=central D C L a from rfl,label]
  dsimp only [guard,rimIndex,edgePort]
  by_cases dir:a.val<8
  · rw [ite_eq_left dir,forward_step a dir,transport_step D C H.shells];ext x; simp [or_comm,or_left_comm]
  · rw [ite_eq_right dir,backward_step a dir j,transport_step D C H.shells];ext x;simp [or_comm,or_assoc,or_left_comm]

private theorem not_guard (j : Fin 8) (k : Fin 9) : central D C L a k≠guard D C H a j := fun eq=>
  mem_interiorSites.mp (inside D C L a k) (eq ▸ C.rim.support_outer _)

structure CoreRows where
  face : Fin 8 → D.Face
  shape : ∀ j,(face j).val=(triple g j).image (central D C L a)
  sum : ∀ f : D.Face→ℝ,(∑ j,f (face j))=∑ t∈original D C,f t

include H in
theorem rows (hit : (family D C L).image vertices=pattern g a) : Nonempty (CoreRows D C L a g) := by
  choose F hf inc using (DiskCovering.N24.Lower.B15.Circle.original_faces D C L g a hit)
  let m:=central D C L a
  have eq (j) : (F j).val=(triple g j).image m := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [triple,Finset.image_insert,Finset.image_singleton]
      exact Finset.insert_subset (inc j 0) (Finset.insert_subset (inc j 1) (Finset.singleton_subset_iff.mpr (inc j 2)))
    · rw [(F j).card,Finset.card_image_of_injective _ (central_inj D C L a),(book g).2.2.2.2 j]
  have inj : Function.Injective F := by
    intro j k same
    have v:=congrArg Subtype.val same
    rw [eq,eq] at v
    have orig:=(Finset.image_injective (central_inj D C L a)) v
    let js : Fin (List.ofFn (triple g)).length := ⟨j.val, by simp⟩
    let ks : Fin (List.ofFn (triple g)).length := ⟨k.val, by simp⟩
    have eqGet : (List.ofFn (triple g)).get js = (List.ofFn (triple g)).get ks := by
      change (List.ofFn (triple g))[js.val] = (List.ofFn (triple g))[ks.val]
      simpa only [List.getElem_ofFn] using orig
    exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp (book g).2.2.2.1) eqGet))
  have all : Finset.univ.image F=original D C := by
    apply Finset.eq_of_subset_of_card_le (by intro f membership;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp membership;exact hf j)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact (DiskCovering.N24.Lower.B15.OuterCapacity.coreCard D C H).le
  exact ⟨⟨F,eq,fun f=>by rw [←all,Finset.sum_image inj.injOn]⟩⟩

def locate (F : CoreRows D C L a g) (j : ℕ) : D.Face :=
  if j < 8 then F.face (tag8 j) else rimFace D C H a (tag8 (j-8))

private theorem item_bound (F : CoreRows D C L a g) (c : ℕ) (ok : validCode c=true) (hu : D.rho≤comparisonRadius)
    (p : Item) (hp : checked g p=true) :
    (p.faces.map (fun j=>DiskCovering.N24.Lower.B15.Rings.OriginalPrices.charge D (central D C L a) c (locate D C H L a g F j))).sum ≤(faceValue c p.row:ℝ) := by
  let m:=central D C L a
  let q:=p.row
  obtain ⟨labels,rest⟩:=Bool.and_eq_true_iff.mp hp
  obtain ⟨xa,xb,ab⟩:=of_decide_eq_true labels
  have inj:=central_inj D C L a
  have sep {x y : ℕ} (xx:x<9) (yy:y<9) (diff:x≠y) : tag9 x≠tag9 y:=fun eq=>diff (by simpa [tag9,Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy] using congrArg Fin.val eq)
  have rim (j : Fin 8) (eq : pair j=endpoints q) :
      (rimFace D C H a j).val={m (tag9 q.a),m (tag9 q.b),guard D C H a j} := by
    rw [rim_shape D C H L a,eq];simp [endpoints,m]
  by_cases primary:p.primary<8
  · rw [ite_eq_left primary] at rest
    obtain ⟨detail,pay⟩:=Bool.and_eq_true_iff.mp rest
    obtain ⟨xc,ac,bc,T⟩:=of_decide_eq_true detail
    have shape : (F.face (tag8 p.primary)).val={m (tag9 q.a),m (tag9 q.b),m (tag9 q.c)} := by
      rw [F.shape,T];simp [m,q]
    by_cases paired:q.paired=true
    · rw [ite_eq_left paired] at pay
      obtain ⟨ra,rb,edgeOK⟩:=of_decide_eq_true pay
      have cap:=shared D m c hu inj ok shape (rim _ edgeOK) (sep xa xb ab) (sep xa xc ac) (sep xb xc bc)
        (not_guard D C H L a _) (by change q.a % 9 < 8; rwa [Nat.mod_eq_of_lt xa])
        (by change q.b % 9 < 8; rwa [Nat.mod_eq_of_lt xb])
      have keep : ∀ u : Fin 8, tag8 u.val = u := fun u => Fin.ext (Nat.mod_eq_of_lt u.isLt)
      simpa [Item.faces, faceValue, locate, keep, q, paired, primary, tag9,
        Nat.mod_eq_of_lt xa, Nat.mod_eq_of_lt xb, Nat.mod_eq_of_lt xc] using cap
    · have cap:=three D m c hu inj ok shape (sep xa xb ab) (sep xa xc ac) (sep xb xc bc)
      simpa [Item.faces,faceValue,locate,q,paired,primary,tag9,Nat.mod_eq_of_lt xa,Nat.mod_eq_of_lt xb,Nat.mod_eq_of_lt xc] using cap
  · rw [ite_eq_right primary] at rest
    obtain ⟨_,ordinary,xc,edgeOK⟩:=of_decide_eq_true rest
    have cap:=two D m c hu inj ok (rim _ edgeOK) (sep xa xb ab) (not_guard D C H L a _)
    simpa [Item.faces,faceValue,locate,q,ordinary,primary,tag9,Nat.mod_eq_of_lt xa,Nat.mod_eq_of_lt xb,xc,slot] using cap

private theorem rim_perm : Function.Bijective (rimIndex D C H a) := by
  apply (finCongr H.shells.symm).bijective.comp
  apply (Finite.injective_iff_bijective).mp
  intro x y e
  by_cases pos : a.val<8
  · simp only [edgePort,ite_eq_left pos] at e;exact perm_site a e
  · simp only [edgePort,ite_eq_right pos] at e;exact (finRotate 8).injective (perm_site a e)

include H in
theorem capacity (c : ℕ) (ok : validCode c=true) (hu : D.rho≤comparisonRadius)
    (hit : (family D C L).image vertices=pattern g a) :
    (∑ f∈original D C,amount D (central D C L a) c f)+
      (∑ j,amount D (central D C L a) c (C.rim.outsideFace j))≤(facePrice g c:ℝ)/10^12 := by
  obtain ⟨F⟩:=rows D C H L a g hit
  let w:=DiskCovering.N24.Lower.B15.Rings.OriginalPrices.charge D (central D C L a) c
  let atF:=locate D C H L a g F
  have cap:=(B14.LeafBill.map_sum_le (items g) (fun p=>(p.faces.map (fun j=>w (atF j))).sum)
    (fun p=>(faceValue c p.row:ℝ)) (fun p m=>item_bound D C H L a g F c ok hu p (List.all_eq_true.mp (book g).2.2.1 p m)))
  have total : (((items g).flatMap Item.faces).map (fun j=>w (atF j))).sum =
      ((List.range 16).map (fun j=>w (atF j))).sum :=
    by
      have P:= (List.mergeSort_perm ((items g).flatMap Item.faces) (·≤·)).symm
      rw [(book g).1] at P
      exact (P.map _).sum_eq
  rw [B14.LeafBill.flatten_sum] at total
  have names : (List.ofFn (fun j : Fin 8=>w (F.face j))) ++ (List.ofFn (fun j : Fin 8=>w (rimFace D C H a j)))=
      (List.range 16).map (fun j=>w (atF j)) := by
    apply List.ext_getElem
    · simp
    · intro j left right
      simp only [List.getElem_map, List.getElem_range]
      have lim : j < 16 := by simpa only [List.length_map, List.length_range] using right
      by_cases h : j < 8
      · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using h), List.getElem_ofFn]
        change w (F.face ⟨j, h⟩) = w (locate D C H L a g F j)
        rw [locate, ite_eq_left h]
        exact congrArg (fun u => w (F.face u)) (Fin.ext (Nat.mod_eq_of_lt h).symm)
      · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt h), List.getElem_ofFn]
        have hj : j - 8 < 8 := by omega
        change w (rimFace D C H a ⟨j - 8, hj⟩) = w (locate D C H L a g F j)
        rw [locate, ite_eq_right h]
        exact congrArg (fun u => w (rimFace D C H a u)) (Fin.ext (Nat.mod_eq_of_lt hj).symm)
  rw [←names,List.sum_append,Fin.sum_ofFn,Fin.sum_ofFn,F.sum] at total
  let e:=Equiv.ofBijective (rimIndex D C H a) (rim_perm D C H a)
  have rimSum : (∑ j,w (rimFace D C H a j))=∑ i,w (C.rim.outsideFace i) := e.sum_comp (fun i => w (C.rim.outsideFace i))
  rw [rimSum] at total
  have terms : ((items g).map (fun p=>(faceValue c p.row:ℝ))).sum=(facePrice g c:ℝ) := by
    have map : (charges g).map (faceValue c)=((items g).map (fun p=>faceValue c p.row)) := by rw [←(book g).2.1,List.map_map];rfl
    simp [facePrice,map]
    rfl
  rw [terms,total] at cap
  simp only [w,DiskCovering.N24.Lower.B15.Rings.OriginalPrices.charge,←Finset.sum_mul] at cap
  linarith only [cap]

end
end DiskCovering.N24.Lower.B15.Rings.Capacity
