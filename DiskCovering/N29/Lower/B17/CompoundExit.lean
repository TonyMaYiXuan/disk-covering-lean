module

public import DiskCovering.N29.Lower.B17.CompoundGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open K11.Classification.SeventeenEleven.Ear (edge face owner_step_of_large start triangle)
open K11.Classification.SeventeenEleven (Original border_turn bound m ownerTurn scaled w)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners rimEdges tripleArea)
open Geometry.Basic (cross length)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

/-- Price the fifteen sides left after excising an actual four-edge face
patch. Its cardinality and oriented area are obtained from the original
triangulation by the caller. -/
theorem patch_impossible (data : OwnerRadii D hb) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hn : n≤29) {i : Slot}
    (shift : let z := fun k => scaled d (ownerAt D hb k)
      Geometry.Basic.SignedAngle.value (z i) (z (i+3))=turn3 D hb i ∧
      turn3 D hb i≤Real.arcsin (1/length (z i))+Real.arcsin (1/length (z (i+3))))
    (a : Orientation D.labels) (orient : ∀ f,0<tripleArea d (a.val f))
    (U : Finset (Finset (Fin n))) (subset : U⊆D.labels.1) (szU : 2≤U.card)
    (patch : let z := fun k => scaled d (ownerAt D hb k)
      (∑ k∈removed i,cross (z k) (z (k+1))/2)-cross (z i) (z (i+3))/2=∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f) : False := by
  let o := ownerAt D hb
  let z := fun k => scaled d (o k)
  let δ := ownerTurn D hb
  let g := turn3 D hb i
  let value := fun u v : Slot => cross (z u) (z v)/2
  let h := fun k : Slot => Price.bond (length (z k))
  let L := removed i
  let K := Finset.univ \ L
  let fee := fun k : Slot => (if k=i+3 then h (i+3) else 0)+(if k=i-1 then h i else 0)
  have indices := (by decide : ∀ i : Slot,(removed i).card=3 ∧ i+3∉removed i ∧ i-1∉removed i ∧
    i+3≠i-1 ∧ i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
  obtain ⟨sz,outer,last,apart,n01,n02,n12⟩ := indices
  have N : K.card=14 := by
    have n := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    change K.card+(removed i).card=17 at n;omega
  have rng (k : Slot) : Contains ownerRange (length (z k)) := data k
  have pos (k : Slot) : 0≤δ k := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have step (k : Slot) : (Price.rate:ℝ)*δ k+Price.charge false+fee k≤value k (k+1) := by
    obtain ⟨cross',_,bound⟩ := owner_step_of_large D M cap hb (fun j => by linarith only [radius_large data j]) k
    change 0≤cross (z k) (z (k+1)) at cross'
    change δ k≤Price.turnLimit false (length (z k))+Price.turnLimit false (length (z (k+1))) at bound
    have e := Price.edge (jump:=false) (rng k) (rng (k+1)) (pos k) bound
    have rev := Price.edge (jump:=false) (rng (k+1)) (rng k) (pos k) (by simpa only [add_comm] using bound)
    have first : (Price.rate:ℝ)*δ k+Price.charge false≤length (z k)*length (z (k+1))/2*Real.sin (δ k)-h k := e
    have second : (Price.rate:ℝ)*δ k+Price.charge false≤length (z k)*length (z (k+1))/2*Real.sin (δ k)-h (k+1) := by
      rw [mul_comm (length (z k))];exact rev
    change _≤cross (z k) (z (k+1))/2
    rw [Geometry.Basic.VectorAngle.cross_eq_of_nonneg cross']
    change _≤length (z k)*length (z (k+1))*Real.sin (δ k)/2
    by_cases near : k=i+3
    · have no : k≠i-1 := fun e => apart (near.symm.trans e)
      simp only [fee,ite_eq_left near,ite_eq_right no,add_zero]
      rw [←near] at ⊢
      nlinarith only [first]
    by_cases far : k=i-1
    · have end' : k+1=i := by rw [far];abel
      simp only [fee,ite_eq_right near,ite_eq_left far,zero_add]
      rw [end'] at second ⊢
      nlinarith only [second]
    · have hn : 0≤h k := le_max_left _ _
      simp only [fee,ite_eq_right near,ite_eq_right far,add_zero]
      nlinarith only [first,hn]
  have gp : 0≤g := by dsimp [g,turn3];exact add_nonneg (add_nonneg (pos _) (pos _)) (pos _)
  have j := Price.edge (jump:=true) (rng i) (rng (i+3)) gp shift.2
  have cut : (Price.rate:ℝ)*g+Price.charge true≤value i (i+3)+h i+h (i+3) := by
    change _≤cross (z i) (z (i+3))/2+_+_
    rw [Geometry.Basic.SignedAngle.cross_value,shift.1]
    change _≤length (z i)*length (z (i+3))*Real.sin g/2+_+_
    change (Price.rate:ℝ)*g+Price.charge true≤length (z i)*length (z (i+3))/2*Real.sin g+(h i+h (i+3)) at j
    nlinarith only [j]
  have kept := Finset.sum_le_sum (s:=K) (fun k _ => step k)
  have K3 : i+3∈K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outer⟩
  have Km : i-1∈K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,last⟩
  have cancel : (∑ k∈K,fee k)=h (i+3)+h i := by simp [fee,Finset.sum_add_distrib,K3,Km]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,cancel,Finset.sum_const,N,nsmul_eq_mul] at kept
  have total := Finset.sum_sdiff (f:=δ) (Finset.subset_univ L)
  have three : (∑ k∈L,δ k)=g := by simp [L,g,turn3,removed,n01,n02,n12,δ,add_assoc]
  change (∑ k∈K,δ k)+(∑ k∈L,δ k)=∑ k,δ k at total
  rw [three] at total
  have charge := mul_le_mul_of_nonneg_left (border_turn D hb M) (by norm_num [Price.rate] : 0≤(Price.rate:ℝ))
  change (Price.rate:ℝ)*(2*Real.pi)≤(Price.rate:ℝ)*(∑ k,δ k) at charge
  rw [←total,mul_add] at charge
  let F := D.labels.1
  have rest := Finset.card_sdiff_add_card_eq_card subset
  have orig := D.incidences.face_count
  have count : (F\U).card≤37 := by
    change F.card+(positiveOwners d).card+2=2*n at orig
    change (F\U).card+U.card=F.card at rest;omega
  have upper := Finset.sum_le_sum (s:=F\U) (fun f hf => DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap a orient M cap (Finset.mem_sdiff.mp hf).1)
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have C : ((F\U).card:ℝ)≤37 := by exact_mod_cast count
  have aggregate := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalArea.area a d) subset
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.stokes] at aggregate
  let V := fun t : Fin n×Fin n => cross (scaled d t.1) (scaled d t.2)/2
  have origArea : (∑ k,value k (k+1))=∑ e∈D.labels.2,V e := by
    rw [(rim17 D hb).2.2,Finset.sum_image]
    · rfl
    · intro k _ t _ eq;exact (rim17 D hb).1 (congrArg Prod.fst eq)
  change _=∑ e∈D.labels.2,V e at aggregate
  have rem := Finset.sum_sdiff (f:=fun k => value k (k+1)) (Finset.subset_univ L)
  change (∑ k∈K,value k (k+1))+(∑ k∈L,value k (k+1))=∑ k,value k (k+1) at rem
  rw [←origArea,←rem] at aggregate
  have piece : (∑ k∈L,value k (k+1))-value i (i+3)=∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f := patch
  norm_num [Price.rate,Price.charge] at charge kept cut
  linarith only [Real.pi_gt_d4,charge,kept,cut,piece,aggregate,upper,C]

/-- Remove exactly the two oriented triangles across the real three-index
edge. Fourteen original ordered edges and the original chord form the
fifteen-edge remainder. Each of its two chord endpoints carries one shared
radial charge, both of which cancel in the same exact area sum. -/
theorem impossible (data : OwnerRadii D hb) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hn : n≤29) {i : Slot} {s : Bool} (fp : face D hb i s∈D.labels.1) : False := by
  let f := face D hb i s
  let m := triangle D hb (origin i s)
  let U : Finset (Finset (Fin n)) := {f,m}
  obtain ⟨a,orient⟩ := D.incidences.recurs.original_orientation M
  have mp := (Finset.mem_filter.mp (mate D hb fp)).2
  have ne : shape i s≠start (origin i s) := (by decide : ∀ i : Slot,∀ s : Bool,shape i s≠start (origin i s)) i s
  have unlike : f≠m := fun eq => ne (Finset.image_injective (rim17 D hb).1 eq)
  have subset : U⊆D.labels.1 := by simpa [U,Finset.insert_subset_iff,f,m] using And.intro fp mp
  apply patch_impossible data M cap hn (jump data M cap fp) a orient U subset (by simp [U,unlike])
  have hm : f∉({m}:Finset (Finset (Fin n))) := fun hit => unlike (Finset.mem_singleton.mp hit)
  simpa only [U,Finset.sum_insert hm,Finset.sum_singleton] using surgery a orient fp

theorem two_nonowners (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    {i j : Slot} (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (three : steps i j=3) :
    ∃ a b : Fin n,a≠b ∧ a∉positiveOwners d ∧ b∉positiveOwners d ∧
      ({a,ownerAt D hb i,ownerAt D hb j}:Finset (Fin n))∈D.labels.1 ∧
      ({b,ownerAt D hb i,ownerAt D hb j}:Finset (Fin n))∈D.labels.1 := by
  let o := ownerAt D hb
  have e := (by decide : ∀ i j : Slot,steps i j=3 → j=i+3) i j three
  subst j
  let E : Finset (Fin n) := {o i,o (i+3)}
  have ne := (rim17 D hb).1.ne ((by decide : ∀ i : Slot,i≠i+3) i)
  have size : E.card=2 := by simp [E,o,ne]
  have eq : (diag i).image o=E := by simp [E,diag]
  have notR : E∉rimEdges D.labels.2 := by
    intro hit;rw [rimEdges,(rim17 D hb).2.2] at hit
    obtain ⟨⟨a,b⟩,h,ident⟩ := Finset.mem_image.mp hit
    obtain ⟨k,_,z⟩ := Finset.mem_image.mp h
    have same : (diag i).image o=({k,nextOwner k}:Finset Slot).image o := by
      rw [eq,Finset.image_insert,Finset.image_singleton]
      exact ident.symm.trans (congrArg (fun t : Fin n×Fin n => ({t.1,t.2}:Finset (Fin n))) z.symm)
    exact ((by decide : ∀ i k : Slot,diag i≠{k,nextOwner k}) i k) (Finset.image_injective (rim17 D hb).1 same)
  obtain ⟨f,mem,es⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp edge)
  have c := D.incidences.recurs.edge_incidence mem (Finset.mem_powersetCard.mp es).1 size
  change (D.labels.1.filter (fun f => E⊆f)).card=(if E∈rimEdges D.labels.2 then 1 else 2) at c
  rw [ite_eq_right notR] at c
  obtain ⟨g,hg,k,hk,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(D.labels.1.filter (fun f => E⊆f)).card)
  have named (f : Finset (Fin n)) (hit : f∈D.labels.1.filter (fun f => E⊆f)) :
      ∃ w,w∉positiveOwners d ∧ f=insert w E := by
    obtain ⟨m,sub⟩ := Finset.mem_filter.mp hit
    have out : ¬f⊆positiveOwners d := by
      intro yes
      obtain ⟨s,fs⟩ := label M cap hn (Finset.mem_filter.mpr ⟨m,yes⟩) (eq.symm ▸ sub)
      exact impossible (owner_radii D hb M coarse cap) M cap hn (fs ▸ m)
    obtain ⟨w,inside,non⟩ := Finset.not_subset.mp out
    have outside : w∉E := by
      rw [←eq];rintro h;obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact non ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    refine ⟨w,non,(Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨inside,sub⟩) ?_).symm⟩
    rw [Finset.card_insert_of_notMem outside,size,(D.incidences.faces _ m).1]
  obtain ⟨a,ao,ag⟩ := named g hg
  obtain ⟨b,bo,bk⟩ := named k hk
  exact ⟨a,b,fun same => diff (ag.trans (same.symm ▸ bk.symm)),ao,bo,
    ag ▸ (Finset.mem_filter.mp hg).1,bk ▸ (Finset.mem_filter.mp hk).1⟩

theorem no_row (T : Original D Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) :
    ¬Row D hb := by
  rintro ⟨i,s,genuine,_⟩
  apply impossible (D:=D) (hb:=hb) _ M cap hn (Finset.mem_filter.mp genuine).1
  intro k
  exact K11.Classification.SeventeenEleven.Domain.owner_range T ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
