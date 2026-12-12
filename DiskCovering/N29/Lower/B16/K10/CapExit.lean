module

public import DiskCovering.N29.Lower.B16.K10.PortWitness
meta import DiskCovering.N29.Lower.B16.K10.PortWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners tripleArea)
open Geometry.Basic (length)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open Residual.Twelve.Receiver.BridgeLeaf
open scoped BigOperators Classical
noncomputable section
def capMode (one split backward : Bool) : Fin 4 := if one then 3 else if split.xor backward then 2 else 1
def capSite (s : Shell) (b : Bool) (deep : Site13) (i : Site13) : Site13 :=
  if h : i.val<10 then shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b ⟨i.val,h⟩) else deep
private theorem patternFalse : ∀ (s j : Shell) (b split : Bool),
    ∀ F ∈ quads (startCap s b j) (capMode false split b),
      F.image (capSite s b 0) ∈ faceSet (Cap.expect ⟨j, [], split, []⟩) := by native_decide

private theorem patternFalse_shell : ∀ (k : Shell) (m : Fin 4),
    (m = 1 ∨ m = 2) → ∀ F ∈ quads k m, ∀ x ∈ F, x.val < 10 := by native_decide

private theorem patternTrue_edges : ∀ (s j : Shell) (b : Bool) (i : Fin 4),
    let k := startCap s b j
    ({shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (k + (i.val : Shell))),
      shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (k + ((i + 1).val : Shell)))} : Finset Site13) ∈
      (edgesOf (quad j)).map (fun e => ({e.1, e.2} : Finset Site13)) := by native_decide

private theorem pattern : ∀ (s j : Shell) (b split one : Bool) (z : Site13) (m : Fin 4),
    (m=0 ∨ m=capMode one split b) → ∀ F∈quads (startCap s b j) m,
      F.image (capSite s b z)∈faceSet (Cap.expect ⟨j,if one then [z] else [],split,[]⟩) := by
  intro s j b split one z m hm F hF
  rcases hm with rfl | rfl
  · simp [quads] at hF
  · cases one with
    | false =>
      have hm12 : capMode false split b = 1 ∨ capMode false split b = 2 := by
        cases split <;> cases b <;> simp [capMode]
      have hlt : ∀ x ∈ F, x.val < 10 := patternFalse_shell (startCap s b j) _ hm12 F hF
      have himg : F.image (capSite s b z) = F.image (capSite s b 0) :=
        Finset.image_congr fun x hx => by simp [capSite, hlt x hx]
      rw [himg]
      exact patternFalse s j b split F hF
    | true =>
      have h3 : capMode true split b = 3 := rfl
      rw [h3] at hF
      have hcs (u : Shell) : capSite s b z (shell13 u) = shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b u) := by
        simp [capSite, shell13, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite, u.isLt]
      have h10 : capSite s b z 10 = z := by simp [capSite]
      have hstep : ∀ i : Fin 4,
          ({z, shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b j + (i.val : Shell))),
            shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b j + ((i + 1).val : Shell)))} : Finset Site13) ∈
            faceSet (Cap.expect ⟨j, [z], split, []⟩) := by
        intro i
        have he := patternTrue_edges s j b i
        dsimp only at he
        obtain ⟨e, heMem, heEq⟩ := List.mem_map.mp he
        simp only [faceSet, Cap.expect, List.mem_toFinset, List.mem_map]
        refine ⟨(e.1, e.2, z), ⟨e, heMem, rfl⟩, ?_⟩
        change ({e.1, e.2, z} : Finset Site13) = _
        have hpair : insert z ({e.1, e.2} : Finset Site13) =
            insert z ({shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b j + (i.val : Shell))),
              shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b j + ((i + 1).val : Shell)))} : Finset Site13) :=
          congrArg (insert z) heEq
        have hcomm : ({e.1, e.2, z} : Finset Site13) = insert z {e.1, e.2} := by
          ext x; simp [or_comm, or_left_comm]
        rw [hcomm, hpair]
      simp only [quads, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
        ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · simpa [Finset.image_insert, Finset.image_singleton, hcs, h10] using hstep 0
      · simpa [Finset.image_insert, Finset.image_singleton, hcs, h10] using hstep 1
      · simpa [Finset.image_insert, Finset.image_singleton, hcs, h10] using hstep 2
      · simpa [Finset.image_insert, Finset.image_singleton, hcs, h10] using hstep 3

variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} {f : Bool} {a : Shell}
theorem positive_shell (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d) (count : (onBlock D.labels.1 Q).card≤14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) (Z : Frame W.drawing row x f a)
    (stamp : areaStamp W.g x f a row.word) : 0≤poly (Z.z∘shell) := by
  let G : Group:=⟨areaForm row.word 2,0⟩
  have priced : isArea row.word G=true := List.any_eq_true.mpr ⟨2,List.mem_finRange _,by simp [G,areaRate]⟩
  have h:=area_paid W Z A Y M cap auto none count identity stamp G priced
  simpa [G,area_values] using h

attribute [local irreducible] capRow DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup mesh word threshold family in
set_option maxHeartbeats 600000 in
theorem cap_exit (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d)
    (count : (onBlock D.labels.1 Q).card≤14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (raw : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a)
    (loc : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i=some x) (read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x=some row)
    (strong : row.kind=3) (small : threshold row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100)
    (paid : (threshold row:ℝ)*r^2 < |poly (d∘v)|)
    (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) (Z : Frame W.drawing row x f a) (T : Orientation D.labels)
    (pos : ∀ t,0<tripleArea d (T.val t)) (V : MeshView W L Z T)
    (chart : chartOK W.g x f a row.word=true) (stamp : areaStamp W.g x f a row.word)
    {c : Cap} (desc : description V.code=some (.cap c)) : False := by
  have bills:=cap_plans i
  have qualifies : row.kind=3 ∧ threshold row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100 := ⟨strong,small⟩
  simp only [testCap,loc,read,ite_eq_left qualifies] at bills
  cases hfamily : family row with
  | none => simp [hfamily] at bills
  | some e =>
    rw [hfamily] at bills
    obtain ⟨source,band,transport,resolve⟩:=of_decide_eq_true bills
    let j:=startCap V.start V.backward c.start
    have posZ:=positive_shell A Y W M cap auto none count identity Z stamp
    have strict : (threshold row:ℝ)*r^2<poly (Z.z∘shell) := by
      simpa [←frame_area W Z,abs_of_nonneg posZ] using paid
    have cash:=wallet W L Z T V pos M desc
    have bound (δ : ℚ) (low : 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-δ≤threshold row)
        (value : 4≤(c.slots.length:ℚ)*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-δ) : False := by
      have fl : 14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(δ:ℝ)≤(threshold row:ℝ) := by exact_mod_cast low
      have fv : 4≤(c.slots.length:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(δ:ℝ) := by exact_mod_cast value
      have tot:=mul_le_mul_of_nonneg_right fl (sq_nonneg r)
      have quad:=mul_le_mul_of_nonneg_right fv (sq_nonneg r)
      linarith only [cash.residue,cash.area,tot,quad,strict]
    have ok:=Bool.and_eq_true_iff.mp V.spec.2
    obtain ⟨_,setEq,_,_,_⟩ := of_decide_eq_true ok.1
    have caps : c.ok (mesh V.code) := by simpa [desc] using ok.2
    obtain ⟨_,num,_,_,sub,per,_,sides⟩ := caps
    by_cases big : 2≤c.deep.length
    · have six : (6:ℚ) ≤ (c.slots.length:ℚ) := by exact_mod_cast (show 6≤c.slots.length by omega)
      have nonnegative : 0 ≤ DiskCovering.N29.Lower.Classification.OriginalArea.faceCap := by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
      have quad : (4:ℚ) ≤ 6*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-2 := by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
      exact bound 2 band (quad.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right six nonnegative) 2))
    have few : c.deep.length<2 := by omega
    let one:=decide (c.deep.length=1)
    let z:=c.deep.getD 0 0
    let m:=capMode one c.split V.backward
    have ns : m≠0 :=
      (by decide : ∀ one split back : Bool, capMode one split back ≠ 0) one c.split V.backward
    have labels : c.deep=if one then [z] else [] := by
      cases h:c.deep with
      | nil=>simp [one,h]
      | cons u us=>
        have lengthBound : (u::us).length < 2 := by
          rw [←h]
          exact few
        have nil : us=[] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at lengthBound
          omega)
        simp [one,z,h,nil]
    have orig {t : Tri13} (ht : t∈c.faces (mesh V.code)) : (nodes t).map L.label∈D.labels.1 := by
      have mem:=per.mem_iff.mpr (List.mem_append_left _ ht)
      have selected : nodes t∈DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source L.index := setEq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,mem,rfl⟩)
      have actualFace:=Finset.mem_image_of_mem (fun t : Finset Site13=>t.map L.label) selected
      rw [L.faces] at actualFace;exact (Finset.mem_filter.mp actualFace).1
    have adjacent : v (W.perm (pose x f a (j+3)))∈neighbors D.labels.1 (v (W.perm (pose x f a j))) := by
      have side : ∀ t : Shell,(shell13 (t+3),shell13 t)∈edgesOf (quad t) := by native_decide
      obtain ⟨t,ht,ha,hb⟩:=sides _ (side c.start)
      have ne : ∀ t : Shell,shell13 t≠shell13 (t+3) := by native_decide
      have ed:=adjacent_of_face (orig ht) (L.label.injective.ne (ne c.start))
        (Finset.mem_map.mpr ⟨_,hb,rfl⟩) (Finset.mem_map.mpr ⟨_,ha,rfl⟩)
      have align : ∀ (s h : Shell) (b : Bool),
          DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b h)=(if b then h+3 else h) ∧
          DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b h+3)=(if b then h else h+3) := by native_decide
      obtain ⟨first,last⟩:=align V.start c.start V.backward
      rw [←V.actual,←V.actual]
      change L.label (shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin _ _ (startCap _ _ _+3)))∈neighbors _ (L.label (shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin _ _ (startCap _ _ _))))
      rw [first,last]
      cases V.backward <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · exact ed
      · exact neighbor_symm ed
    have good : ¬DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun z : Shell=>(word e).getD z.val 0) j (j+3) := by
      intro bad
      have h:=(transport f a j (j+3)).2 bad
      rw [←raw] at h
      exact DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden_edge W M cap adjacent h
    have selectsOne : ∀ one split back : Bool, capMode one split back = 3 → one = true := by decide
    have cover:=resolve j m ns
    rw [coverage,ite_eq_right good] at cover
    let mode : Fin 4 := if (capRow e j 0).isSome then 0 else m
    cases hc : capRow e j 0 <|> capRow e j m with
    | none =>
      rw [hc] at cover
      obtain ⟨only,limited⟩:=of_decide_eq_true cover
      have atOne : one=true := selectsOne one c.split V.backward only
      have sizeOne : c.deep.length=1 := of_decide_eq_true atOne
      rw [sizeOne] at num
      apply bound (119/100) limited
      norm_num [num,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
    | some chosen =>
      rw [hc] at cover
      cases price : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup chosen with
      | none => simp [price] at cover
      | some sheet =>
        simp only [price] at cover
        have input : physicalCapRow e j mode sheet := of_decide_eq_true cover
        have sameWord : sheet.word=row.word := input.1.trans source.symm
        have pick : mode=0 ∨ mode=m := by
          by_cases ready : (capRow e j 0).isSome=true
          · exact Or.inl (ite_eq_left ready)
          · exact Or.inr (ite_eq_right ready)
        have oneMode : mode=3 → c.slots.length=4 := by
          intro main
          have keep : m=3 := by
            rcases pick with zero|eq
            · exact ((by decide : (0 : Fin 4) ≠ 3) (zero.symm.trans main)).elim
            · exact eq.symm.trans main
          have ho : one=true := selectsOne one c.split V.backward keep
          have so : c.deep.length=1 := of_decide_eq_true ho
          rw [num,so]
        let site:=capSite V.start V.backward z
        let p:=fun a:Site13=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L.label (site a)))
        apply cap_excludes A Y W M coarse cap auto none count identity Z cash price input ⟨num.symm ▸ Nat.le_add_right 2 (2*c.deep.length),oneMode⟩
          (sameWord.symm ▸ chart) (sameWord.symm ▸ stamp) p
        · intro j
          simp [p,site,capSite,shell13,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite,j.isLt,Z.shellAt,W.inner]
          exact congrArg (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d i)) (V.actual j)
        · intro F mem
          have fv:=pattern V.start c.start V.backward c.split one z mode pick F mem
          have expect : Cap.expect ⟨c.start,if one then [z] else [],c.split,[]⟩=c.expect := by
            unfold Cap.expect;rw [←labels]
          rw [expect,←sub few] at fv
          obtain ⟨t,ht,faceEq⟩:=List.mem_map.mp (List.mem_toFinset.mp fv)
          obtain ⟨w,_,rod⟩:=D.face_rods M.covering (orig ht)
          refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) w,?_⟩
          intro q hq
          rw [show p q=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L.label (site q))) from rfl,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
          exact (rod _ (Finset.mem_map.mpr ⟨_,faceEq.symm ▸ Finset.mem_image_of_mem site hq,rfl⟩)).1
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
