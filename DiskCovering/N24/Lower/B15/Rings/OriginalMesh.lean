module

public import DiskCovering.N24.Lower.B15.Rings.ActualClock

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.OriginalMesh
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B15.Rings.ActualClock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N24.Lower.B15.SharpMap
open scoped Classical BigOperators
noncomputable section

def sh (i : Fin 9) : Fin 24 := Fin.natAdd 15 i
def ow (j : ℕ) : Fin 24 := (label15 j).castLE (by decide)
def deepTriple (core : Core) (i : Fin 8) : RingFace :=
  (sh (corner core i 0),sh (corner core i 1),sh (corner core i 2))

def head (W : Fin 8→List ℕ) (i : Fin 8) : RingFace :=
  (ow (offset W i.val),sh (Fin.castAdd 1 ((finRotate 8).symm i)),sh (Fin.castAdd 1 i))

def segment (W : Fin 8→List ℕ) (i : Fin 8) (j : Fin (W i).length) : List RingFace :=
  let p:=offset W i.val+before (W i) j.val
  let d:=(W i).get j
  let face:RingFace:=(sh (Fin.castAdd 1 i),ow p,ow (p+d))
  face::(if d=2 then [(ow p,ow (p+1),ow (p+d))] else [])

def mesh (core : Core) (W : Fin 8→List ℕ) : List RingFace :=
  (List.ofFn (deepTriple core))++List.ofFn (head W)++
    (List.finRange 8).flatMap (fun i=>(List.finRange (W i).length).flatMap (segment W i))

def codeTriple (e : RingFace) := faceCode e.1 e.2.1 e.2.2
def codes (core : Core) (W : Fin 8→List ℕ) := (mesh core W).map codeTriple

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (hb : D.B=15) (a : Action) (L : Labels D C)

def site (v : Fin 24) : Fin D.m :=
  if bound : v.val<15 then ownerAtSlot D C H hb a v.val
  else L.site (act a ⟨v.val-15,by have :=v.isLt;omega⟩)

theorem inner_site (v : Fin 9) : site D C H hb a L (sh v)=L.site (act a v) := by
  unfold sh site
  simp only [Fin.val_natAdd,show ¬15+v.val<15 by omega]
  apply congrArg L.site;apply congrArg (act a);apply Fin.ext;simp

theorem shell_site (j : Fin 8) :
    site D C H hb a L (sh (Fin.castAdd 1 j))=C.rim.vertex (order D C H a j) := by
  rw [inner_site, site_act, Circle.CoreLabels.shell_cast D C L H.shells]
  rfl

theorem outer_site (n : ℕ) : site D C H hb a L (ow n)=ownerAtSlot D C H hb a n := by
  change (if h : n%15<15 then _ else _)=_
  rw [dite_eq_left (Nat.mod_lt _ (by decide))]
  have eq : Fin.ofNat 15 (n % 15) = Fin.ofNat 15 n := Fin.ext (Nat.mod_mod _ _)
  change ownerAtSlot D C H hb a (n % 15) = ownerAtSlot D C H hb a n
  unfold ownerAtSlot indexAtSlot
  apply congrArg D.boundary.owner
  apply congrArg (Fin.cast hb.symm)
  apply congrArg (fun z=>base D C H hb a+z)
  unfold signed
  split <;> rw [eq]

theorem deep_site (hr : R≤comparisonRadius) : sqNorm (D.center (site D C H hb a L 23))≤D.rho^2 := by
  have deep:=L.deep 0
  change L.site 8∈deepSites D.center at deep
  obtain ⟨v,hv,rad⟩:=DiskCovering.N24.Lower.B14.deep_origin_rod D ((D.rho_lt.le.trans hr).trans_lt comparison_lt_quarter)
  have same:=Finset.card_le_one.mp H.one_deep.le v hv (L.site 8) deep
  change sqNorm (D.center (site D C H hb a L (sh 8)))≤D.rho^2
  rw [inner_site,show act a 8=8 from by simp [act],←same];exact rad

private theorem baseEnds (hr : R≤comparisonRadius) (j : Fin 8) :
    ∃ f : D.Face,f.val={ownerAtSlot D C H hb a (offset (row D C H a) j.val),
      C.rim.vertex (order D C H a ((finRotate 8).symm j)),C.rim.vertex (order D C H a j)} := by
  let u:=(finRotate 8).symm j
  let s:=order D C H a j
  let t:=order D C H a u
  have back : finRotate 8 u=j := (finRotate 8).apply_symm_apply _
  have z:=placed_node D C H hb a hr j 0 (Nat.zero_le _)
  simp only [before,List.take_zero,List.sum_nil,Nat.add_zero] at z
  rw [←z]
  by_cases fwd : a.val<8
  · have flag : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a=false:=by simp [DiskCovering.N24.Lower.B15.Rings.ActualClock.flip,show ¬8≤a.val by omega]
    have ne : s=finRotate _ t := by
      have hit:=congrArg (Fin.cast H.shells.symm) (forward_step a fwd u)
      rw [back] at hit
      exact hit.trans (transport_step D C H.shells _)
    have start := (DiskCovering.N24.Lower.B15.Rings.ActualClock.ends D C H hb hr s).1
    have id : owner D C H a j 0 (Nat.zero_le _)=guard D C t := by
      have e : owner D C H a j 0 (Nat.zero_le _)=guard D C (previous C.rim s) := start _ (by simp [flag])
      rw [ne] at e
      exact e.trans (congrArg (guard D C) ((finRotate C.rim.size).symm_apply_apply t))
    refine ⟨C.rim.outsideFace t,?_⟩
    rw [C.rim.outside_vertices,id,guard_label]
    change _={C.rim.support t,C.rim.vertex t,C.rim.vertex s}
    rw [ne]; ext v; simp [or_comm, or_assoc]
  · have flag : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a=true:=by simp [DiskCovering.N24.Lower.B15.Rings.ActualClock.flip,show 8≤a.val by omega]
    have ne : t=finRotate _ s := by
      have hit:=congrArg (Fin.cast H.shells.symm) (backward_step a fwd u)
      rw [back] at hit
      exact hit.trans (transport_step D C H.shells _)
    have id : owner D C H a j 0 (Nat.zero_le _)=guard D C s :=
      (DiskCovering.N24.Lower.B15.Rings.ActualClock.ends D C H hb hr s).2 _ (by
        change (if DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a then len D C H a j - 0 else 0) = len D C H a j
        simp [flag])
    refine ⟨C.rim.outsideFace s,?_⟩
    rw [C.rim.outside_vertices,id,guard_label]
    change _={C.rim.support s,C.rim.vertex t,C.rim.vertex s}
    rw [ne]; ext v; simp [or_comm, or_left_comm]

private theorem physical_ear (p : DiskCovering.N24.Lower.B15.OuterPrices.positions D C) (ear : DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=2) :
    let e:=DiskCovering.N24.Lower.B15.OuterPrices.ends D C H p
    ∃ f : D.Face,f.val={D.boundary.owner e.1,D.boundary.owner (D.boundary.next e.1),D.boundary.owner e.2} := by
  let e:=DiskCovering.N24.Lower.B15.OuterPrices.ends D C H p
  obtain ⟨shape,dir⟩:=DiskCovering.N24.Lower.B15.OuterPrices.labels D C H p
  have endpoint:=DiskCovering.N24.Lower.B15.OuterPrices.endpoint D C H p
  rw [ear] at endpoint
  have last : DiskCovering.N24.Lower.Geometry.GuardPocket.site D e.1 2=D.boundary.owner e.2 := congrArg D.boundary.owner endpoint
  obtain ⟨_,_,_,_,distinct,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover _ dir
  have chord : VoronoiAdjacent D.center (DiskCovering.N24.Lower.Geometry.GuardPocket.site D e.1 0) (DiskCovering.N24.Lower.Geometry.GuardPocket.site D e.1 2) := by
    rw [last]
    change VoronoiAdjacent D.center (D.boundary.owner e.1) (D.boundary.owner e.2)
    exact ⟨distinct, D.witness (DiskCovering.N24.Lower.B15.OuterPrices.face D C p), D.witness_nearest _ (by rw [shape]; simp [e]),
      D.witness_nearest _ (by rw [shape]; simp [e])⟩
  obtain ⟨f,F⟩:=DiskCovering.N24.Lower.Geometry.GuardPocket.two_face D e.1 chord
  rw [last] at F
  exact ⟨f, F⟩

private theorem next_index (n : ℕ) :
    if DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a then D.boundary.next (indexAtSlot D C H hb a (n+1))=indexAtSlot D C H hb a n
      else D.boundary.next (indexAtSlot D C H hb a n)=indexAtSlot D C H hb a (n+1) := by
  have rot (x : Fin D.B) : (D.boundary.next x).cast hb=x.cast hb+(1:Fin 15) := by
    apply Fin.ext
    change (x.val+1)%D.B=(x.val+1)%15
    exact congrArg (fun n => (x.val + 1) % n) hb
  have inj : Function.Injective (Fin.cast hb) := (finCongr hb).injective
  by_cases rev : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a=true
  · rw [ite_eq_left rev]
    apply inj;rw [rot]
    simp only [indexAtSlot, Fin.cast_cast, Fin.cast_eq_self, signed_add]
    have one : signed (DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a) 1 = -(1 : Fin 15) := by rw [signed, ite_eq_left rev]; rfl
    rw [one]
    abel
  · rw [ite_eq_right rev]
    apply inj;rw [rot]
    simp only [indexAtSlot, Fin.cast_cast, Fin.cast_eq_self, signed_add]
    have one : signed (DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a) 1 = (1 : Fin 15) := by rw [signed, ite_eq_right rev]; rfl
    rw [one, add_assoc]

def lives (z : Fin 24→Fin D.m) (t : RingFace) : Prop :=
  ∃ f : D.Face,z t.1∈f.val ∧ z t.2.1∈f.val ∧ z t.2.2∈f.val

private theorem segment_at (hr : R≤comparisonRadius) (i : Fin 8) (j : Fin (row D C H a i).length)
    (t : RingFace) (m : t∈segment (row D C H a) i j) : lives D (site D C H hb a L) t := by
  let W:=row D C H a
  let k : Fin (len D C H a i):=⟨j.val,by simpa [row] using j.isLt⟩
  let p:=physical D C H a i k
  let e:=DiskCovering.N24.Lower.B15.OuterPrices.ends D C H p
  let d:=DiskCovering.N24.Lower.B15.OuterPrices.span D C H p
  let n:=offset W i.val+before (W i) j.val
  let Z:=ownerAtSlot D C H hb a
  let idx:=indexAtSlot D C H hb a
  have wd : (W i).get j = d := by
    change (List.ofFn _)[j.val] = d
    rw [List.getElem_ofFn]
  have eq : (owner D C H a i k.val k.isLt.le, owner D C H a i (k.val + 1) k.isLt) =
      if DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a then (e.2, e.1) else e := endpoints D C H a i k
  have start:=placed_node D C H hb a hr i k.val k.isLt.le
  have finish:=placed_node D C H hb a hr i (k.val+1) k.isLt
  have prog : before (W i) (k.val+1)=before (W i) k.val+d := by
    rw [DiskCovering.N24.Lower.B15.Rings.ActualClock.nextBefore _ j.isLt];exact congrArg _ wd
  rw [prog,←Nat.add_assoc] at finish
  have ends :
      if DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a then D.boundary.owner e.2=Z n ∧ D.boundary.owner e.1=Z (n+d)
        else D.boundary.owner e.1=Z n ∧ D.boundary.owner e.2=Z (n+d) := by
    by_cases rev : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a=true
    · rw [ite_eq_left rev] at eq ⊢
      exact ⟨(congrArg D.boundary.owner (congrArg Prod.fst eq)).symm.trans start,
        (congrArg D.boundary.owner (congrArg Prod.snd eq)).symm.trans finish⟩
    · rw [ite_eq_right rev] at eq ⊢
      exact ⟨(congrArg D.boundary.owner (congrArg Prod.fst eq)).symm.trans start,
        (congrArg D.boundary.owner (congrArg Prod.snd eq)).symm.trans finish⟩
  change t∈(sh (Fin.castAdd 1 i),ow n,ow (n+(W i).get j))::
      (if (W i).get j=2 then [(ow n,ow (n+1),ow (n+(W i).get j))] else []) at m
  rw [wd] at m
  rcases List.mem_cons.mp m with rfl|rest
  · obtain ⟨shape,_⟩:=DiskCovering.N24.Lower.B15.OuterPrices.labels D C H p
    refine ⟨DiskCovering.N24.Lower.B15.OuterPrices.face D C p,?_⟩
    simp only [shell_site,outer_site,shape]
    let F : Finset (Fin D.m) := {C.rim.vertex (order D C H a i), D.boundary.owner e.1, D.boundary.owner e.2}
    change C.rim.vertex (order D C H a i) ∈ F ∧ Z n ∈ F ∧ Z (n + d) ∈ F
    by_cases rev : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a = true
    · rw [ite_eq_left rev] at ends
      rw [← ends.1, ← ends.2]
      simp [F]
    · rw [ite_eq_right rev] at ends
      rw [← ends.1, ← ends.2]
      simp [F]
  · by_cases two : d=2
    · simp only [ite_eq_left two,List.mem_singleton] at rest
      subst t
      obtain ⟨f,F⟩:=physical_ear D C H p two
      refine ⟨f,?_⟩
      simp only [outer_site,F]
      let T : Finset (Fin D.m) := {D.boundary.owner e.1, D.boundary.owner (D.boundary.next e.1), D.boundary.owner e.2}
      change Z n ∈ T ∧ Z (n + 1) ∈ T ∧ Z (n + d) ∈ T
      by_cases rev : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a=true
      · rw [ite_eq_left rev] at ends
        have nn : n + d = n + 1 + 1 := by omega
        have low : e.1 = idx (n + 1 + 1) := D.owner_injective (ends.2.trans (congrArg Z nn))
        have middle : D.boundary.next (idx (n + 1 + 1)) = idx (n + 1) := by
          simpa only [ite_eq_left rev] using next_index D C H hb a (n + 1)
        rw [← low] at middle
        rw [←ends.1,←ends.2,show Z (n+1)=D.boundary.owner (D.boundary.next e.1) from congrArg D.boundary.owner middle.symm]
        simp [T]
      · rw [ite_eq_right rev] at ends
        have low : e.1=idx n:=D.owner_injective ends.1
        have middle : D.boundary.next (idx n) = idx (n + 1) := by
          simpa only [ite_eq_right rev] using next_index D C H hb a n
        rw [← low] at middle
        rw [←ends.1,←ends.2,show Z (n+1)=D.boundary.owner (D.boundary.next e.1) from congrArg D.boundary.owner middle.symm]
        simp [T]
    · simp [two] at rest

open B14.CentralWire in
private theorem same_code {v t : RingFace} (z : Fin 24→Fin D.m) (vreal : lives D z v)
    (eq : codeTriple v=codeTriple t) : lives D z t := by
  have h := DiskCovering.N24.Lower.B14.tripleCode_inj ((sorted_code v.1 v.2.1 v.2.2).trans (eq.trans (sorted_code t.1 t.2.1 t.2.2).symm))
  obtain ⟨a,b,c⟩:=h
  have set : ({z v.1,z v.2.1,z v.2.2}:Finset _)=({z t.1,z t.2.1,z t.2.2}:Finset _) := by
    rw [←sorted_set z v.1 v.2.1 v.2.2,a,b,c,sorted_set]
  obtain ⟨f,hi,hj,hk⟩:=vreal
  have sub : ({z v.1,z v.2.1,z v.2.2}:Finset _)⊆f.val :=
    Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk))
  rw [set] at sub
  exact ⟨f,sub (by simp),sub (by simp),sub (by simp)⟩

theorem realized (hr : R≤comparisonRadius) (core : Core)
    (classified : (family D C L).image vertices=pattern core a) :
    ∃ P : Placed D hb (codes core (row D C H a)),
      P.site=site D C H hb a L ∧ sqNorm (D.center (P.site 23))≤D.rho^2 := by
  let z:=site D C H hb a L
  have hit (t : RingFace) (ht : t∈mesh core (row D C H a)) : lives D z t := by
    rcases List.mem_append.mp ht with left|right
    · rcases List.mem_append.mp left with coreF|rim
      · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp coreF
        obtain ⟨f,_,inc⟩:=DiskCovering.N24.Lower.B15.Circle.original_faces D C L core a classified j
        exact ⟨f,by simpa only [deepTriple,z,inner_site] using inc 0,by simpa only [deepTriple,z,inner_site] using inc 1,
          by simpa only [deepTriple,z,inner_site] using inc 2⟩
      · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp rim
        obtain ⟨f,F⟩:=baseEnds D C H hb a hr j
        refine ⟨f,?_⟩
        simp [z,head,outer_site,shell_site,F]
    · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp right
      obtain ⟨j,_,seg⟩:=List.mem_flatMap.mp hi
      exact segment_at D C H hb a L hr i j t seg
  let b:=base D C H hb a
  refine ⟨⟨z,b,DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a,?_,?_⟩,rfl,deep_site D C H hb a L hr⟩
  · intro j
    have cast : ow j.val = j.castLE (by decide) :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    change site D C H hb a L (j.castLE _) = _
    rw [← cast, outer_site]
    unfold ownerAtSlot indexAtSlot
    apply congrArg D.boundary.owner;apply Fin.ext
    have fj : Fin.ofNat 15 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    change (b + signed (DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a) j.val).val =
      (if DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a then b.val + 15 - j.val else b.val + j.val) % 15
    by_cases neg : DiskCovering.N24.Lower.B15.Rings.ActualClock.flip a = true
    · rw [signed, ite_eq_left neg, fj, Fin.val_add, Fin.val_neg]
      have hj := j.isLt
      split
      · rename_i zero
        have h0 : j.val = 0 := congrArg Fin.val zero
        omega
      · omega
    · rw [signed, ite_eq_right neg, fj, Fin.val_add, ite_eq_right neg]
  · intro x y z' m
    obtain ⟨t,ht,num⟩:=List.mem_map.mp m
    exact same_code D z (hit t ht) (t:=(x,y,z')) num

end
end DiskCovering.N24.Lower.B15.Rings.OriginalMesh
