module

public import DiskCovering.N29.Lower.B16.K10.CrossTerms
meta import DiskCovering.N29.Lower.B16.K10.CrossTerms

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes integral edgeValue)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open Residual.Twelve.Receiver.BridgeLeaf
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} {f : Bool} {a : Shell}
def startCap (s : Shell) (b : Bool) (j : Shell) := if b then s-(j+3) else j-s
def actualQuad (z : Node→Point) (j : Shell) := polygonAt z [(shell j),shell (j+1),shell (j+2),shell (j+3)]
def quadForm (q : ℚ) (j : Shell) : Form := polygonForm q [(shell j),shell (j+1),shell (j+2),shell (j+3)]
structure Wallet (z : Node→Point) (j : Shell) (r : ℝ) (count : Nat) : Prop where
  chord : sqDist (z (shell j)) (z (shell (j+3))) ≤ 4*r^2
  nonnegative : 0≤actualQuad z j
  area : actualQuad z j≤4*r^2
  residue : poly (z∘shell)-actualQuad z j ≤ (14-(count:ℝ))*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2

private theorem capWord (p : Site13→Point) (j : Shell) : loopValue p (quad j)=
    (cross (p (shell13 j)) (p (shell13 (j+1)))+cross (p (shell13 (j+1))) (p (shell13 (j+2)))+
     cross (p (shell13 (j+2))) (p (shell13 (j+3)))+cross (p (shell13 (j+3))) (p (shell13 j)))/2 := by
  have form : ∀ i : Shell, edgesOf (quad i)=[(shell13 i,shell13 (i+1)),(shell13 (i+1),shell13 (i+2)),
    (shell13 (i+2),shell13 (i+3)),(shell13 (i+3),shell13 i)] := by native_decide
  rw [loopValue,form]
  simp [integral,edgeValue];ring

theorem wallet (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) (Z : Frame W.drawing row x f a)
    (T : Orientation D.labels) (V : MeshView W L Z T) (pos : ∀ u,0<tripleArea d (T.val u)) (M : CappedMinimum 29 n r d)
    {c : Cap} (desc : description V.code=some (.cap c)) :
    Wallet Z.z (startCap V.start V.backward c.start) r c.slots.length := by
  let j:=startCap V.start V.backward c.start
  let p:=fun k : Site13=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L.label k))
  let sig:=fun t : Tri13=>if V.backward then -value p t else value p t
  let ts:=mesh V.code
  have spec:=Bool.and_eq_true_iff.mp V.spec.2
  obtain ⟨len,src,card,distinct,closed⟩ := of_decide_eq_true spec.1
  have cc : c.ok ts := by simpa [desc,ts] using spec.2
  obtain ⟨nodup,number,cycle,unique,small,perm,lenrest,sides⟩ := cc
  have real (t : Tri13) (m : t∈ts) : (nodes t).map L.label∈D.labels.1 := by
    have h : nodes t∈DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source L.index := src ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,m,rfl⟩)
    have placed:=Finset.mem_image_of_mem (fun F : Finset Site13=>F.map L.label) h
    rw [L.faces] at placed;exact (Finset.mem_filter.mp placed).1
  have each (t : Tri13) (m : t∈ts) : 0 ≤ sig t ∧ sig t≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
    rw [show sig t=DiskCovering.N29.Lower.Classification.OriginalArea.raw T d ((nodes t).map L.label) from V.signed t m]
    refine ⟨?_,DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering (real _ m)⟩
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (real _ m)]
    exact div_nonneg (pos _).le (by norm_num)
  have capmem {t} (m : t∈c.faces ts) : t∈ts := perm.mem_iff.mpr (List.mem_append_left _ m)
  have changeSum (ls : List Tri13) : (ls.map sig).sum=(if V.backward then -(ls.map (value p)).sum else (ls.map (value p)).sum) := by
    induction ls with
    | nil => simp [sig]
    | cons h t ih =>
      cases eq : V.backward <;> simp [sig,eq] at ih ⊢
      linarith only [ih]
  have part : ((c.faces ts).map sig).sum=(if V.backward then -loopValue p (quad c.start) else loopValue p (quad c.start)) := by
    rw [changeSum,chain_sum cycle]
  have lookup (k : Shell) : Z.z (shell k)=p (shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin V.start V.backward k)) := by
    simp [p,V.actual,Z.shellAt,W.inner]
  have rotate : ∀ (s j : Shell) (b : Bool) (i : Fin 4),
      DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b (startCap s b j + (i.val:Shell))=if b then j+((3-i.val:Nat):Shell) else j+(i.val:Shell) := by native_decide
  have points (i : Fin 4) : Z.z (shell (j+(i.val:Shell)))=
      p (shell13 (if V.backward then c.start+((3-i.val:Nat):Shell) else c.start+(i.val:Shell))) := by
    rw [lookup,rotate]
  have quadCost : actualQuad Z.z j=(if V.backward then -loopValue p (quad c.start) else loopValue p (quad c.start)) := by
    have terms : actualQuad Z.z j =
        cross (Z.z (shell j)) (Z.z (shell (j+1)))/2 +
        (cross (Z.z (shell (j+1))) (Z.z (shell (j+2)))/2 +
          (cross (Z.z (shell (j+2))) (Z.z (shell (j+3)))/2 +
            (cross (Z.z (shell (j+3))) (Z.z (shell j))/2 + 0))) := rfl
    have h0:=points 0;have h1:=points 1;have h2:=points 2;have h3:=points 3
    rw [terms,capWord]
    cases b:V.backward <;> norm_num [b] at h0 h1 h2 h3 ⊢
    all_goals rw [h0,h1,h2,h3]
    all_goals unfold cross; ring
  have lower : 0≤((c.faces ts).map sig).sum := List.sum_nonneg (fun y m=>by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp m;exact (each _ (capmem ht)).1)
  have limit (e : Site13×Site13) (h : e∈edgesOf (quad c.start)) (ne : e.1≠e.2) :
      sqDist (p e.1) (p e.2)≤(2*r)^2 := by
    obtain ⟨t,ht,ha,hb⟩:=sides e h
    have edge:=adjacent_of_face (real t (capmem ht)) (L.label.injective.ne ne)
      (Finset.mem_map.mpr ⟨_,ha,rfl⟩) (Finset.mem_map.mpr ⟨_,hb,rfl⟩)
    have bound:=edge_length D M.covering edge
    simp only [p,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    change sqNorm (vsub (d (L.label e.1)) (d (L.label e.2))) ≤ (2*r)^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) bound 2
  have ringSide : ∀ (s : Shell) (i : Fin 4),
      let t : Fin 4:=i+1
      (shell13 (s+(i.val:Shell)),shell13 (s+(t.val:Shell)))∈edgesOf (quad s) ∧
       shell13 (s+(i.val:Shell))≠shell13 (s+(t.val:Shell)) := by native_decide
  have rod (i : Fin 4) := limit _ (ringSide c.start i).1 (ringSide c.start i).2
  have v0:=rod 0;have v1:=rod 1;have v2:=rod 2;have v3:=rod 3
  norm_num at v0 v1 v2 v3
  have bound:= square_bound _ _ _ _ r v0 v1 v2 v3
  rw [←capWord] at bound
  have tail {ls : List Tri13} (included : ∀t∈ls,t∈ts) : (ls.map sig).sum ≤ (ls.length:ℝ)*((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) := by
    induction ls with
    | nil=>simp
    | cons h t ih=>
      have hh := (each h (included h (List.mem_cons_self ..))).2
      have tt:=ih (fun u hu=>included _ (List.mem_cons_of_mem h hu))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one,add_one_mul]
      linarith only [hh,tt]
  have rest:=tail (ls:=c.rest ts) (fun t m=>perm.mem_iff.mpr (List.mem_append_right _ m))
  have nrest : ((c.rest ts).length:ℝ)+(c.slots.length:ℝ)=14 := by exact_mod_cast lenrest
  have complete : poly (Z.z∘shell)=((c.faces ts).map sig).sum+((c.rest ts).map sig).sum := by
    rw [←V.total];simpa [sig,ts,p,List.map_append] using (perm.map sig).sum_eq
  refine ⟨?_,?_,?_,?_⟩
  · have h0:=points 0;have h3:=points 3
    change sqDist (Z.z (shell j)) (Z.z (shell (j+3))) ≤ 4*r^2
    cases b:V.backward <;> norm_num [b] at h0 h3
    · rw [h0,h3,sqDist_swap]; nlinarith only [v3]
    · rw [h0,h3]; nlinarith only [v3]
  · rw [quadCost,←part];exact lower
  · rw [quadCost];cases V.backward <;> simp <;> linarith only [(abs_le.mp bound).1,(abs_le.mp bound).2]
  · have lenR : ((c.rest ts).length:ℝ)=14-(c.slots.length:ℝ) := by linarith
    rw [lenR] at rest;rw [quadCost,←part,complete];linarith only [rest]
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
