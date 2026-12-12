module

public import DiskCovering.N28.Lower.Classification.AnnularReading
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.Energy.Annulus
public import DiskCovering.N28.Lower.Energy.BandWords

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.AnnularRodRows
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N28.Lower.Classification.AnnularReading
open B16.LowDegree.ElevenShell.StarExclusion (sharp_le_triangleCap)
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt)
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators

abbrev areaCap := B16.LowDegree.ElevenShell.StarExclusion.triangleCap

private theorem areaCap_real : (areaCap : ℝ) = 129903810568 / 10^11 := by
  norm_num [areaCap]

/-- The original polygonal ring, using one witness for each SOO or SSO
triangle. Vertices are numbered after the boundary switches. -/
def incoming {k : Nat} (g : Fin k → Nat) (i : Fin k) :=
  ((List.ofFn g).take i.val).sum

def outer (b x : Nat) := b+x%b
def shell (b k x : Nat) := 2*b+x%k

def strip (b : Nat) {k : Nat} (g : Fin k → Nat) (i : Fin k) : List (List Nat) :=
  (List.ofFn fun j : Fin (g i) => [outer b (incoming g i+j.val),
    outer b (incoming g i+(j.val+1)),shell b k i.val]) ++
  [[shell b k i.val,outer b (incoming g i+g i),shell b k (i.val+1)]]

def faces (b : Nat) {k : Nat} (g : Fin k → Nat) := (List.ofFn (strip b g)).flatten

def rod (b : Nat) {k : Nat} (g : Fin k → Nat) (a c : Site) : Prop :=
  (a.val<b ∧ (c.val=b+a.val ∨ c.val=outer b (a.val+1))) ∨
  (2*b+k≤a.val ∧ ∃ f∈((faces b g)[a.val-(2*b+k)]?).toList,c.val∈f)
instance (b : Nat) {k : Nat} (g : Fin k → Nat) (a c : Site) : Decidable (rod b g a c) := by
  unfold rod
  infer_instance

def test (b : Nat) {k : Nat} (g : Fin k → Nat) (q : Charge) : Bool :=
  match q with
  | .rod a c _ l => decide (l=1 ∧ rod b g a c)
  | .diagonal a _ => decide (a.val<b)
  | .lowerArea arcs _ _ => decide (arcs=cycle 0 b)
  | .upperArea arcs _ c => decide
      ((arcs=cycle b b ∧ c=(54-(b:ℚ))*areaCap) ∨
       (arcs=cycle (2*b) k ∧ c=(54-2*(b:ℚ)-k)*areaCap))
  | _ => false

open scoped Classical
noncomputable section

variable {b k : Nat} [NeZero b] [NeZero k] {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}
variable (A : Frame d σ C) {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading b C.count rev)

def label (n : Nat) : Fin 28 :=
  if n<2*b then C.owner (O.map (Fin.ofNat b (n-b)))
  else A.rim.vertex (S.map (Fin.ofNat k (n-2*b)))

private theorem owner_id (x : Nat) : label A S O (outer b x)=C.owner (O.map (Fin.ofNat b x)) := by
  have h := Nat.mod_lt x (NeZero.pos b)
  simp [label,outer,show b+x%b<2*b by omega,Fin.ofNat]

theorem shell_id (x : Nat) : label A S O (shell b k x)=A.rim.vertex (S.map (Fin.ofNat k x)) := by
  simp [label,shell,show ¬2*b+x%k<2*b by omega,Fin.ofNat]

def member (f : List Nat) : Prop :=
  ∃ F : VoronoiFace d,∀ x∈f,b≤x ∧ x<2*b+k ∧ label A S O x∈F.val

theorem original (H : Faces A S O) {f : List Nat}
    (hf : f∈faces b (fun i => A.advance (S.map i))) : member A S O f := by
  let g := fun i => A.advance (S.map i)
  obtain ⟨l,hl,hf⟩ := List.mem_flatten.mp hf
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hl
  subst l
  have pref : ((word A S).take (i.val+1)).sum=incoming g i+g i := by
    rw [List.take_succ_eq_append_getElem (by simp only [word_length]; exact i.isLt),List.sum_append,List.sum_singleton]
    simp only [word,List.getElem_ofFn,incoming,g]
  have hbnd (x : Nat) : b≤outer b x ∧ outer b x<2*b+k := by
    have := Nat.mod_lt x (NeZero.pos b); unfold outer; omega
  have sbnd (x : Nat) : b≤shell b k x ∧ shell b k x<2*b+k := by
    have := Nat.mod_lt x (NeZero.pos k); unfold shell; omega
  have id₀ : Fin.ofNat k i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have id₁ : Fin.ofNat k (i.val+1)=finRotate k i := Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  rcases List.mem_append.mp hf with hm|hr
  · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
    subst f
    obtain ⟨t,ht⟩ := H.middle i j
    refine ⟨t,?_⟩
    intro x hx
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx :
      x=outer b (incoming g i+j.val) ∨ x=outer b (incoming g i+(j.val+1)) ∨ x=shell b k i.val) with rfl|rfl|rfl
    · exact ⟨(hbnd _).1,(hbnd _).2,by rw [owner_id,ht]; simp [incoming,g,word]⟩
    · exact ⟨(hbnd _).1,(hbnd _).2,by rw [owner_id,ht]; simp [incoming,g,word]⟩
    · exact ⟨(sbnd _).1,(sbnd _).2,by rw [shell_id,id₀,ht]; simp⟩
  · have he := List.mem_singleton.mp hr
    subst f
    obtain ⟨t,ht⟩ := H.rim i
    refine ⟨t,?_⟩
    intro x hx
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx :
      x=shell b k i.val ∨ x=outer b (incoming g i+g i) ∨ x=shell b k (i.val+1)) with rfl|rfl|rfl
    · exact ⟨(sbnd _).1,(sbnd _).2,by rw [shell_id,id₀,ht]; simp⟩
    · exact ⟨(hbnd _).1,(hbnd _).2,by rw [owner_id,ht,pref]; simp⟩
    · exact ⟨(sbnd _).1,(sbnd _).2,by rw [shell_id,id₁,ht]; simp⟩

def witness (m : Nat) : Point :=
  let fs := faces b (fun i => A.advance (S.map i))
  match fs[m]? with
  | none => (0,0)
  | some f => if h : member A S O f then h.choose.witness else (0,0)

def point (i : Site) : Point := reflected rev (
  if h : i.val<b then C.switch (O.edge ⟨i.val,h⟩)
  else if i.val<2*b+k then d (label A S O i.val)
  else witness A S O (i.val-(2*b+k)))

theorem leg (H : Faces A S O) (hn : NormalizedCover d upperRadius) (a c : Site)
    (h : rod b (fun i => A.advance (S.map i)) a c) :
    sqDist (point A S O a) (point A S O c)≤upperRadius^2 := by
  unfold point
  rw [reflected_distance]
  rcases h with ⟨ha,he⟩|⟨ha,f,hf,hc⟩
  · let i : Fin b := ⟨a.val,ha⟩
    have hroot := C.switch_cells (O.edge i)
    have hm (j : Fin b) : label A S O (b+j.val)=C.owner (O.map j) := by
      have e : Fin.ofNat b j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      simpa only [outer, Nat.mod_eq_of_lt j.isLt, e] using owner_id A S O j.val
    have st := O.step i
    have touch : sqDist (C.switch (O.edge i)) (d (C.owner (O.map i)))≤upperRadius^2 ∧
        sqDist (C.switch (O.edge i)) (d (C.owner (O.map (finRotate b i))))≤upperRadius^2 := by
      have l := cell_distance_le hn.covering hroot.1
      have r := cell_distance_le hn.covering hroot.2
      rw [next_eq_rotate C] at r
      cases rev <;> simp only [AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,ite_true] at l r st ⊢
      · exact ⟨l,by rw [st]; exact r⟩
      · exact ⟨st ▸ r,l⟩
    have legAt (j : Fin b) (hj : c.val=b+j.val) :
        (if h : c.val<b then C.switch (O.edge ⟨c.val,h⟩)
          else if c.val<2*b+k then d (label A S O c.val) else witness A S O (c.val-(2*b+k)))=d (C.owner (O.map j)) := by
      have h2 : c.val<2*b+k := by have := j.isLt; omega
      rw [dite_eq_right (show ¬c.val < b by omega), ite_eq_left h2, hj, hm]
    rw [dite_eq_left ha]
    rcases he with he|he
    · rw [legAt i he]; exact touch.1
    · rw [legAt (finRotate b i) (by simpa only [outer,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,i] using he)]
      exact touch.2
  · cases hg : (faces b (fun i => A.advance (S.map i)))[a.val-(2*b+k)]? with
    | none => simp [hg] at hf
    | some t =>
      have eq : f=t := by simpa [hg] using hf
      subst f
      let hm := original A S O H (List.mem_of_getElem? hg)
      obtain ⟨lo,hi,inc⟩ := hm.choose_spec c.val hc
      simp only [show ¬a.val<b by omega,show ¬a.val<2*b+k by omega,
        show ¬c.val<b by omega,hi,ite_eq_left,witness,hg,hm,dite_eq_left]
      exact cell_distance_le hn.covering (hm.choose.witness_mem hn.no_three_collinear _ inc)

theorem anchor (width : 2*b+k≤86) (i : Fin b) :
    point A S O (siteAt i.val)=reflected rev (C.switch (O.edge i)) := by
  have h : i.val<86 := by have := i.isLt; omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,i.isLt]

theorem center (width : 2*b+k≤86) (n : Nat) (h : b≤n ∧ n<2*b+k) :
    point A S O (siteAt n)=reflected rev (d (label A S O n)) := by
  have h' : n<86 := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h',h.2,show ¬n<b by omega]

theorem owner (width : 2*b+k≤86) (i : Fin b) : point A S O (siteAt (b+i.val))=
    reflected rev (d (C.owner (O.map i))) := by
  rw [center A S O width _ (by have := i.isLt; omega)]
  have h := owner_id A S O i.val
  simpa [outer,Fin.ofNat,Nat.mod_eq_of_lt i.isLt] using congrArg (fun x => reflected rev (d x)) h

theorem rim (width : 2*b+k≤86) (i : Fin k) : point A S O (siteAt (2*b+i.val))=
    reflected rev (d (A.rim.vertex (S.map i))) := by
  rw [center A S O width _ (by have := i.isLt; omega)]
  have h := shell_id A S O i.val
  simpa [shell,Fin.ofNat,Nat.mod_eq_of_lt i.isLt] using congrArg (fun x => reflected rev (d x)) h

theorem cycle_area {n t} (P : Fin n → Point)
    (h : ∀ i : Fin n,(point A S O) (siteAt (t+i.val))=P i) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (cycle t n) (point A S O)=(∑ i,cross (P i) (P (finRotate n i)))/2 := by
  unfold DiskCovering.N28.Lower.Energy.Area.Network.area cycle
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,h,h]

theorem winding (width : 2*b+k≤86) (hc : NormalizedCover d upperRadius) : OrderedWinding (cycle 0 b) (point A S O) := by
  let e := finCongr (show (cycle 0 b).length=b by simp [cycle])
  let M := O.map
  let g (i : Fin b) := 2*Real.pi*((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if rev then M (finRotate b i) else C.next (M i)))
  have dom (i) : 0≤g i ∧ g i≤2*Real.arcsin (U:ℝ) := by
    let v := if rev then M (finRotate b i) else C.next (M i)
    have hl := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) v
    have hu := ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hc (by norm_num [upperRadius,upperRadiusQ]) hc.covering v).2
    change _≤Real.arcsin upperRadius/Real.pi at hu
    have he := (le_div_iff₀ Real.pi_pos).mp hu
    change 0≤2*Real.pi*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v ∧ 2*Real.pi*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v≤2*Real.arcsin upperRadius
    constructor
    · positivity
    · linarith only [he,mul_comm Real.pi ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v)]
  have tot : (∑ i,g i)=2*Real.pi := by
    simp only [g,←Finset.mul_sum]
    have s : ∑ i,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if rev then M (finRotate b i) else C.next (M i))=1 := by
      cases h : rev
      · simp only [Bool.false_eq_true, ite_false, next_eq_rotate C]
        exact ((M.trans (finRotate C.count)).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
      · simp only [ite_true]; exact (((finRotate b).trans M).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
    rw [s,mul_one]
  have step (i : Fin b) :
      let a := reflected rev (C.switch (O.edge i))
      let v := reflected rev (C.switch (O.edge (finRotate b i)))
      cross a v=Real.sin (g i) ∧ sqDist a v=2*(1-Real.cos (g i)) := by
    dsimp only
    have h1 := O.step i
    have h2 := O.step (finRotate b i)
    by_cases hr : rev = true
    · simp only [AnnularReading.Reading.edge, reflected, g, M, hr, ite_true] at h2 ⊢
      have h := switch_step C (O.map (finRotate b (finRotate b i)))
      rw [next_eq_rotate C, h2] at h
      rw [reflect_cross,reflect_distance,sqDist_swap]
      exact ⟨by dsimp [cross] at h ⊢; linarith only [h.1],h.2⟩
    · simp only [AnnularReading.Reading.edge, reflected, g, M, hr] at h1 ⊢
      rw [h1, ← next_eq_rotate C]
      exact switch_step C _
  refine ⟨fun i => g (e i),fun i => dom _,(e.sum_comp g).trans tot,?_⟩
  intro i
  have hi : (e i).val = i.val := rfl
  simp only [cycle, List.getElem_ofFn, Int.cast_one, one_mul, zero_add]
  rw [← hi, ← Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (e i), anchor A S O width, anchor A S O width]
  exact step (e i)

theorem rim_area {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C) :
    (∑ i, cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))))/2 ≤
    ((Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card:ℝ)*(3*Real.sqrt 3/4)*σ^2 := by
  let Q := originalBlock A.root
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d Q
  let v : Fin n×Fin n → ℝ := fun e => cross (d e.1) (d e.2)
  have hs := sum_faces_eq_boundary F (fun f => directedEdges (positiveTriangle f)) v
    (fun f _ g _ e hf hg => directed_edge_unique A.diagram.normalized f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  change _= ∑ e∈Geometry.CentralPatch.CentralPatchBoundary.rim d Q,v e at hs
  rw [A.rim.rim_complete, Finset.sum_image (by
    intro i _ j _ h
    exact A.rim.vertex.injective (congrArg Prod.fst h))] at hs
  have hmap : F.image Subtype.val = Geometry.CentralPatch.CentralPatchEuler.faceSets d Q := by
    ext t
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨f.prop,(Finset.mem_filter.mp hf).2⟩
    · intro h
      obtain ⟨ht,hQ⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ⟩,rfl⟩
  have hcnt : F.card=(Geometry.CentralPatch.CentralPatchEuler.faceSets d Q).card := by
    rw [←hmap,Finset.card_image_of_injective _ Subtype.val_injective]
  have H := Finset.sum_le_sum (s:=F) (fun f _ => DiskCovering.N28.Lower.Classification.FaceBudget.face_bound A.diagram.normalized f)
  simp only [Finset.sum_const,nsmul_eq_mul,hcnt] at H
  change (∑ f∈F,∑ e∈directedEdges (positiveTriangle f),v e)≤_ at H
  rw [hs] at H
  dsimp only [v,Prod.fst,Prod.snd,Q] at H
  linarith only [H]

theorem physical (width : 2*b+k≤86) (hb : C.count=b)
    (hu : σ≤upperRadius) (hc : NormalizedCover d upperRadius) (H : Faces A S O)
    (q : Charge) (hq : test b (fun i => A.advance (S.map i)) q=true) : q.Physical (point A S O) := by
  have hk : k=A.rim.size := by simpa using Fintype.card_congr S.map
  cases q with
  | rod a c w l =>
    obtain ⟨rfl,ok⟩ := of_decide_eq_true (p:=l=1 ∧ rod b _ a c) hq
    simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical, DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized, upperRadius] using leg A S O H hc a c ok
  | diagonal a w =>
    let i : Fin b := ⟨a.val,of_decide_eq_true hq⟩
    have e : siteAt i.val=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    change sqNorm (point _ _ _ a)=1
    rw [←e,anchor A S O width]
    cases rev <;> simp [reflected,reflect_norm,C.switch_unit]
  | lowerArea as w x =>
    have h : as=cycle 0 b := of_decide_eq_true hq
    subst as
    obtain ⟨g,dom,tot,read⟩ := winding A S O width hc
    exact ⟨g,dom,tot,fun i => (read i).1⟩
  | upperArea as w c =>
    rcases of_decide_eq_true (p:=(as=cycle b b ∧ c=(54-(b:ℚ))*areaCap) ∨
      (as=cycle (2*b) k ∧ c=(54-2*(b:ℚ)-k)*areaCap)) hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [cycle_area A S O _ (owner A S O width),area_read O (fun j => d (C.owner j))]
      simp only [← next_eq_rotate C]
      have ha := DiskCovering.N28.Lower.Classification.FaceBudget.budget C hc (by norm_num [upperRadius,upperRadiusQ])
      have hf := Geometry.Radial.BoundaryFaceOrientation.face_count C hc (by norm_num [upperRadius,upperRadiusQ])
      rw [hb] at hf
      let n := (voronoiFaces d).card
      have nr : (n:ℝ)=54-(b:ℝ) := by
        have h : n+b=54 := by dsimp [n]; omega
        exact eq_sub_of_add_eq (by exact_mod_cast h)
      have cap := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right sharp_le_triangleCap (sq_nonneg upperRadius)) (show 0≤(n:ℝ) by positivity)
      push_cast
      rw [← areaCap_real]
      change _ ≤ (54 - (b : ℝ)) * (areaCap : ℝ) * upperRadius^2
      rw [← nr]
      nlinarith only [ha, cap]
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [cycle_area A S O _ (rim A S O width),area_read S (fun j => d (A.rim.vertex j))]
      let n := (Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card
      have hf := A.faces
      have hi := boundary_card_add_interior_card d
      rw [←C.count_eq_boundary_card,hb] at hi
      have hQ := Finset.card_le_card (originalBlock_subset A.root)
      have bound : n+2*b+k≤54 := by dsimp [n]; omega
      have hreal : (n:ℝ)≤54-2*(b:ℝ)-k := by
        have h : (n:ℝ)+2*(b:ℝ)+k≤54 := by exact_mod_cast bound
        linarith only [h]
      have rad := (sq_le_sq₀ A.diagram.normalized.covering.1 hc.covering.1).mpr hu
      have tri : 0≤(3*Real.sqrt 3/4:ℝ) := by positivity
      have hc₀ := mul_le_mul_of_nonneg_right sharp_le_triangleCap (sq_nonneg σ)
      have hc₁ := mul_le_mul_of_nonneg_left rad (tri.trans sharp_le_triangleCap)
      have hc₂ := mul_le_mul_of_nonneg_left (hc₀.trans hc₁) (show 0≤(n:ℝ) by positivity)
      have hc₃ := mul_le_mul_of_nonneg_right hreal (mul_nonneg (tri.trans sharp_le_triangleCap) (sq_nonneg upperRadius))
      have hr := rim_area A
      change _≤(n:ℝ)*(3*Real.sqrt 3/4)*σ^2 at hr
      change _ ≤ ((54 - 2 * (b : ℚ) - k) * areaCap : ℚ) * (U : ℝ)^2
      push_cast
      rw [← areaCap_real]
      change _ ≤ (54 - 2 * (b : ℝ) - k) * (areaCap : ℝ) * upperRadius^2
      calc
        _ ≤ (n : ℝ) * (3 * Real.sqrt 3 / 4 * σ^2) := by simpa only [mul_assoc] using hr
        _ ≤ (n : ℝ) * ((areaCap : ℝ) * upperRadius^2) := hc₂
        _ ≤ _ := by simpa only [mul_assoc] using hc₃
  | _ => simp [test] at hq

end
end DiskCovering.N28.Lower.Classification.AnnularRodRows
