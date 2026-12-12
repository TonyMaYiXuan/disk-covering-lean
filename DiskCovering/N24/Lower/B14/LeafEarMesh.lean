module

public import DiskCovering.N24.Lower.B14.LeafEarPaths

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafLive
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14.LeafArc DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.LeafEarBill DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
noncomputable section
open scoped Classical
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
variable (P : Placement D C) (site : Fin 24 ↪ Fin D.m)
  (own : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))

include own

private theorem owner {x : ℕ} (hx : x<14) :
    site (siteLabel x)=D.boundary.owner (P.O (ringLabel x)) := by
  have e : siteLabel x=ownerId (ringLabel x) := Fin.ext (by dsimp [siteLabel,ownerId,ringLabel];omega)
  rw [e,own]

theorem cap_face {e : Fin D.B} (ear : Ear D e) (mid : ℕ) (lo : 0<mid) (hi : mid<14)
    (mark : P.O (ringLabel mid)=D.boundary.next e) : HasOriginalFace D site (capTriangle mid).id := by
  obtain ⟨f,shape⟩:=ear
  let l:=ringLabel (mid-1)
  let m:=ringLabel mid
  let r:=ringLabel ((mid+1)%14)
  have lm : finRotate 14 l=m := Fin.ext (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];dsimp [l,m,ringLabel];omega)
  have mr : finRotate 14 m=r := Fin.ext (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];dsimp [m,r,ringLabel];omega)
  have A:=P.owner_next l
  have B:=P.owner_next m
  rw [lm] at A;rw [mr] at B
  change HasOriginalFace D site (tri (mid-1) mid ((mid+1)%14))
  apply coded site (by omega) (by omega) (by omega) f
  rw [owner P site own (by omega : mid-1<14),owner P site own hi,owner P site own (by omega : (mid+1)%14<14)]
  change f.val={D.boundary.owner (P.O l),D.boundary.owner (P.O m),D.boundary.owner (P.O r)}
  cases hr : P.rev
  · simp only [hr,Bool.false_eq_true,ite_false] at A B
    have el : P.O l=e := D.boundary.next_injective (A.trans mark)
    rw [el,←B,mark];exact shape
  · simp only [hr,ite_true] at A B
    have er : P.O r=e := D.boundary.next_injective (B.trans mark)
    rw [er,←A,mark,shape];ext x;simp [or_comm,or_assoc]

theorem strip_faces (hk : C.rim.size=8) (r : Fin 8) (sig mid left leaf : ℕ)
    (lo : 0<mid) (hi : mid<14) {a : Fin D.m} (shell : ∀ j : Fin 8,site (siteLabel (14+j.val))=C.rim.vertex (P.S (j.cast hk.symm)))
    (lv : site 23=a) (leaf_id : fan sig 9=leaf) (j : Fin 8)
    (bound : prefixAt r.val sig j.val+widthAt r.val sig j.val≤13)
    (begin : beginAt P (P.S (j.cast hk.symm))=live P mid (prefixAt r.val sig j.val))
    (step : ∀ h<widthAt r.val sig j.val,
      pairFace P (if j.val=r.val ∧ left≤h ∧ h<left+leaf then a else C.rim.vertex (P.S (j.cast hk.symm)))
        mid (prefixAt r.val sig j.val+h))
    (bridges : j=r → left+leaf≤widthAt r.val sig j.val ∧
      bridgeFace P a (C.rim.vertex (P.S (j.cast hk.symm))) mid (prefixAt r.val sig j.val+left) ∧
      bridgeFace P a (C.rim.vertex (P.S (j.cast hk.symm))) mid (prefixAt r.val sig j.val+left+leaf)) :
    ∀ t∈DiskCovering.N24.Lower.B14.LeafEarBill.strip r.val sig left mid j.val,HasOriginalFace D site t := by
  let start:=prefixAt r.val sig j.val
  let len:=widthAt r.val sig j.val
  let v:=P.S (j.cast hk.symm)
  let idx (k : ℕ):=liftOwner mid (start+k)
  have idxlt (k : ℕ) : idx k<14 := Nat.mod_lt _ (by decide)
  have bind (k : ℕ) (kl : k≤len) : site (siteLabel (idx k))=D.boundary.owner (live P mid (start+k)) := by
    have b : start+k≤13 := by change start+len≤13 at bound;omega
    rw [owner P site own (idxlt k)]
    exact congrArg D.boundary.owner (congrArg P.O (expand mid _ lo hi b).symm)
  let prev : Fin 8:=⟨(j.val+7)%8,by omega⟩
  have nn : finRotate C.rim.size (prev.cast hk.symm)=j.cast hk.symm := by
    apply Fin.ext;rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];change ((j.val+7)%8+1)%C.rim.size=j.val
    rw [hk];have:=j.isLt;omega
  have nxt:=P.shell_next (prev.cast hk.symm)
  rw [nn] at nxt
  have j24 : 14+j.val<24 := by have:=j.isLt;omega
  have p24 : 14+prev.val<24 := by have:=prev.isLt;omega
  have rim : HasOriginalFace D site (tri (idx 0) (14+prev.val) (14+j.val)) := by
    have pos:=bind 0 (Nat.zero_le _)
    rw [Nat.add_zero,←begin] at pos
    change site (siteLabel (idx 0)) = D.boundary.owner (beginAt P v) at pos
    cases hr : P.rev
    · simp only [hr,Bool.false_eq_true,ite_false] at nxt
      have pr : previous C.rim v=P.S (prev.cast hk.symm) :=
        (finRotate _).injective ((next_previous _ _).trans nxt.symm)
      apply coded site (by have:=idxlt 0;omega) p24 j24 (C.rim.outsideFace (P.S (prev.cast hk.symm)))
      rw [C.rim.outside_vertices,pos,shell,shell,nxt]
      simp only [beginAt,hr,Bool.false_eq_true,ite_false,pr,guard_label]
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · simp only [hr,ite_true] at nxt
      apply coded site (by have:=idxlt 0;omega) p24 j24 (C.rim.outsideFace v)
      rw [C.rim.outside_vertices,pos,shell,shell,nxt]
      simp only [beginAt,hr,ite_true,guard_label]
      ext x
      simp only [v,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have edge (h : ℕ) (hl : h<len) : HasOriginalFace D site (tri (14+centerAt r.val sig left j.val h) (idx h) (idx (h+1))) := by
    obtain ⟨f,E⟩:=step h hl
    have size : 14+centerAt r.val sig left j.val h<24 := by dsimp [centerAt];split <;> omega
    apply coded site size (by have:=idxlt h;omega) (by have:=idxlt (h+1);omega) f
    rw [bind h hl.le,bind (h+1) (by omega),E]
    by_cases hit : j.val=r.val ∧ left≤h ∧ h<left+leaf
    · simp only [centerAt,leaf_id,ite_eq_left hit,show siteLabel (14+9)=23 from rfl,lv,start,←Nat.add_assoc]
    · simp only [centerAt,leaf_id,ite_eq_right hit,shell,start,←Nat.add_assoc]
  have bridge (eq : j.val=r.val) (h : ℕ) (e : h=left ∨ h=left+leaf) :
      HasOriginalFace D site (tri (idx h) (14+j.val) 23) := by
    obtain ⟨small,B1,B2⟩:=bridges (Fin.ext eq)
    have lim : h≤len := by rcases e with l|l <;> omega
    have B : bridgeFace P a (C.rim.vertex v) mid (start+h) := by
      rcases e with e|e
      · simpa only [e] using B1
      · simpa only [e,Nat.add_assoc] using B2
    obtain ⟨f,E⟩:=B
    apply coded site (by have:=idxlt h;omega) j24 (by decide) f
    rw [bind h lim,shell,show siteLabel 23=23 from rfl,lv,E]
    ext x
    simp only [v,Finset.mem_insert,Finset.mem_singleton]
    tauto
  intro t mem
  rcases List.mem_cons.mp mem with H|tail
  · simpa only [H] using rim
  rcases List.mem_append.mp tail with edges|bs
  · obtain ⟨h,hr,rfl⟩:=List.mem_map.mp edges
    exact edge h (List.mem_range.mp hr)
  · by_cases eq : j.val=r.val
    · rw [ite_eq_left eq] at bs
      rcases List.mem_cons.mp bs with H|Z
      · simpa only [H] using bridge eq left (Or.inl rfl)
      · have H:=List.mem_singleton.mp Z
        simpa only [H,leaf_id] using bridge eq (left+leaf) (Or.inr rfl)
    · rw [ite_eq_right eq] at bs
      exact False.elim (List.not_mem_nil bs)

end
end DiskCovering.N24.Lower.B14.LeafLive
