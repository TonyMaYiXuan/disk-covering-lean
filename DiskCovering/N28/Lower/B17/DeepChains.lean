module

public import DiskCovering.N28.Lower.B17.ClippedNinePorts.PortLinks
public import DiskCovering.N28.Lower.B17.TwoDeep
meta import DiskCovering.N28.Lower.B17.ClippedNinePorts.PortLinks
meta import DiskCovering.N28.Lower.B17.TwoDeep

@[expose] public section

namespace DiskCovering.N28.Lower.B17.TwoDeep
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Rod.TwoLayerBoundaryCount
open B18.SingleDeep.Links (site site_injective)
open scoped Classical
noncomputable section

abbrev Colour := Fin 4
def sameSide (u v : Colour) : Prop := u=3 ∨ v=3 ∨ u=v
instance (u v : Colour) : Decidable (sameSide u v) := by unfold sameSide; infer_instance

def localRule (c : Fin 9 → Colour) : Prop :=
  (∀ i,c i=0 → c (i+1)≠0) ∧
  (∀ i,c i≠0 → c (i+1)≠0 → sameSide (c i) (c (i+1))) ∧
  (∀ i,c (i+1)=0 → sameSide (c i) (c (i+2))) ∧ (∃ i,c i=1) ∧ (∃ i,c i=2)
instance (c : Fin 9 → Colour) : Decidable (localRule c) := by unfold localRule; infer_instance

def ends (c : Fin 9 → Colour) := (List.finRange 9).filter (fun i => c i=3)

def sides (c : Fin 9 → Colour) (a b : Fin 9) (flip : Bool) : Prop :=
  ∀ i : Fin 9,i≠a → i≠b → c i≠0 →
    c i=(if decide (a < i ∧ i < b) != flip then 1 else 2)
instance (c : Fin 9 → Colour) (a b : Fin 9) (flip : Bool) : Decidable (sides c a b flip) := by
  unfold sides; infer_instance

def passing (c : Fin 9 → Colour) : Bool :=
  match ends c with
  | [a,b] => decide (localRule c → sides c a b false ∨ sides c a b true)
  | _ => true

/-- The finite ring check uses only the four actual neighbor statuses at each shell vertex. -/
theorem every_reading : ∀ c : Fin 9 → Colour,passing c=true := by native_decide

theorem ordered_ends : ∀ a b : Fin 9,a<b →
    (List.finRange 9).filter (fun i => decide (i=a ∨ i=b))=[a,b] := by decide

theorem ordered {c : Fin 9 → Colour} {a b : Fin 9} (hab : a<b)
    (he : ∀ i,c i=3 ↔ i=a ∨ i=b) (hc : localRule c) :
    sides c a b false ∨ sides c a b true := by
  have eq : ends c=[a,b] := by
    rw [← ordered_ends a b hab]
    unfold ends
    apply List.filter_congr
    intro i hi
    simp only [he i]
  have h:=every_reading c
  rw [passing,eq] at h
  exact (of_decide_eq_true h) hc

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def colour {h9 : A.rim.size=9} (x y : Fin 28) (i : Fin 9) : Colour :=
  if VoronoiAdjacent d x (site A h9 i) then
    if VoronoiAdjacent d y (site A h9 i) then 3 else 1
  else if VoronoiAdjacent d y (site A h9 i) then 2 else 0

private theorem bits {u v : Prop} [Decidable u] [Decidable v] :
    let c : Colour := if u then (if v then 3 else 1) else (if v then 2 else 0)
    (c=0 ↔ ¬u ∧ ¬v) ∧ (c=1 ↔ u ∧ ¬v) ∧ (c=2 ↔ ¬u ∧ v) ∧ (c=3 ↔ u ∧ v) := by
  by_cases a : u <;> by_cases b : v <;> simp [a,b]

private theorem common {h9 : A.rim.size=9} {x y : Fin 28} (hd : deepSites d={x,y})
    {i j : Fin 9} (h : CommonFace A h9 x y i j) :
    (VoronoiAdjacent d x (site A h9 i) ∧ VoronoiAdjacent d x (site A h9 j)) ∨
    (VoronoiAdjacent d y (site A h9 i) ∧ VoronoiAdjacent d y (site A h9 j)) := by
  obtain ⟨z,hz,f,hf⟩:=h
  have dz : z∈deepSites d := hd.symm ▸ hz
  have hi:=in_face A f (by rw [hf]; simp : z∈f.val)
    (by rw [hf]; simp : site A h9 i∈f.val) (nonshell A dz h9 i)
  have hj:=in_face A f (by rw [hf]; simp : z∈f.val)
    (by rw [hf]; simp : site A h9 j∈f.val) (nonshell A dz h9 j)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inl ⟨hi,hj⟩
  · exact Or.inr ⟨hi,hj⟩

theorem Ports.end_colours {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hxy : VoronoiAdjacent d x y) (hp : PrivateWitnesses d σ) (i : Fin 9) :
    colour A (h9:=h9) x y i=3 ↔ i=P.first ∨ i=P.second := by
  unfold colour
  rw [bits.2.2.2]
  have from_face (F : VoronoiFace d) (hF : F.val={x,y,site A h9 i}) :
      VoronoiAdjacent d x (site A h9 i) ∧ VoronoiAdjacent d y (site A h9 i) :=
    ⟨in_face A F (by rw [hF]; simp) (by rw [hF]; simp)
      (nonshell A (by rw [hd]; simp : x∈deepSites d) h9 i),
     in_face A F (by rw [hF]; simp) (by rw [hF]; simp)
      (nonshell A (by rw [hd]; simp : y∈deepSites d) h9 i)⟩
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨F,hF⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
      A.diagram.normalized hp hxy hy (symm hx)
    have comp := P.complete F (by rw [hF]; simp) (by rw [hF]; simp)
    have atPort (j : Fin 9) (he : F.val={x,y,site A h9 j}) : i=j := by
      have hm : site A h9 i∈F.val := by rw [hF]; simp
      rw [he] at hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with h|h|h
      · exact (nonshell A (by rw [hd]; simp : x∈deepSites d) h9 i h.symm).elim
      · exact (nonshell A (by rw [hd]; simp : y∈deepSites d) h9 i h.symm).elim
      · exact site_injective A h9 h
    rcases comp with e|e
    · exact Or.inl (atPort _ ((congrArg Subtype.val e).trans P.first_vertices))
    · exact Or.inr (atPort _ ((congrArg Subtype.val e).trans P.second_vertices))
  · rintro (rfl|rfl)
    · exact from_face _ P.first_vertices
    · exact from_face _ P.second_vertices

private theorem tip_middle (i : Fin 9) : (i-1)+1=i := by revert i; decide
private theorem tip_next (i : Fin 9) : i+1-1=i := by revert i; decide

theorem tip_colour {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y}) (hne : x≠y)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) (i : Fin 9) :
    colour A (h9:=h9) x y i=0 ↔ Tip A h9 i := by
  unfold colour
  rw [bits.1]
  constructor
  · intro hh
    by_contra ht
    by_cases hnxt : Tip A h9 (i+1)
    · have hs : Starts A h9 i := by simpa only [Tip,tip_next] using hnxt
      rcases common A hd (skip_face A h9 hd hu hn hp i hs) with h|h
      · exact hh.1 h.1
      · exact hh.2 h.1
    · rcases common A hd (regular_face A h9 hd hu hn i ht hnxt) with h|h
      · exact hh.1 h.1
      · exact hh.2 h.1
  · intro h
    have h₁:=no_deep_at_tip A h9 hd hne hu hn hp h
    have h' : deepSites d={y,x} := hd.trans (Finset.pair_comm _ _)
    have h₂:=no_deep_at_tip A h9 h' hne.symm hu hn hp h
    simpa only [tip_middle] using And.intro h₁ h₂

private theorem compatible {x y : Fin 28} {h9 : A.rim.size=9} (hd : deepSites d={x,y}) {i j : Fin 9}
    (hf : CommonFace A h9 x y i j) :
    sameSide (colour A (h9:=h9) x y i) (colour A (h9:=h9) x y j) := by
  rcases common A hd hf with ⟨hi,hj⟩|⟨hi,hj⟩
  all_goals unfold colour sameSide
  all_goals split_ifs <;> simp_all

/-- Count all true shell neighbors of either deep site, retaining the other
deep site exactly once. -/
theorem deep_degree {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hxy : VoronoiAdjacent d x y) :
    (neighbors d x).card=1+(Finset.univ.filter (fun i : Fin 9 =>
      VoronoiAdjacent d x (site A h9 i))).card := by
  let S:=Finset.univ.filter (fun i : Fin 9 => VoronoiAdjacent d x (site A h9 i))
  have hx : x∈deepSites d := by rw [hd]; simp
  have hy : y∈deepSites d := by rw [hd]; simp
  have he : neighbors d x=insert y (S.image (site A h9)) := by
    ext z
    constructor
    · intro hz
      have ha:=mem_neighbors.mp hz
      have hm:=block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hx)
        (Finset.mem_sdiff.mp hx).2 ha
      rcases label A h9 hd hm with h|h|⟨i,hi⟩
      · exact (ha.1 h.symm).elim
      · simp [h]
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ ha⟩,hi⟩))
    · rintro hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact mem_neighbors.mpr hxy
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
        exact mem_neighbors.mpr (Finset.mem_filter.mp hi).2
  have off : y∉S.image (site A h9) := by
    intro hy'
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hy'
    exact nonshell A hy h9 i hi.symm
  rw [he,Finset.card_insert_of_notMem off,Finset.card_image_of_injective _ (site_injective A h9),Nat.add_comm]

/-- The two actual deep labels occupy complementary arcs of the retained shell.
The optional interchange only names which deep is on the increasing DDS arc. -/
theorem Ports.local_rule {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hne : x≠y) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    localRule (colour A (h9:=h9) x y) := by
  let c:=colour A (h9:=h9) x y
  have adj:=adjacent A h9 hd hne hu hn hp
  have ends_ := Ports.end_colours A P hd adj hp
  have tips:=tip_colour A h9 hd hne hu hn hp
  have hx : x∈deepSites d := by rw [hd]; simp
  have hy : y∈deepSites d := by rw [hd]; simp
  have h4x:=interior_degree_at_least_four A.diagram.normalized hp x
    (mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1)
  have h4y:=interior_degree_at_least_four A.diagram.normalized hp y
    (mem_interiorSites.mp (Finset.mem_sdiff.mp hy).1)
  have ex : ∃ i,c i=1 := by
    by_contra! no
    have sub : (Finset.univ.filter (fun i : Fin 9 => VoronoiAdjacent d x (site A h9 i)))⊆{P.first,P.second} := by
      intro i hi
      have ex:= (Finset.mem_filter.mp hi).2
      by_cases ey : VoronoiAdjacent d y (site A h9 i)
      · simpa only [Finset.mem_insert,Finset.mem_singleton] using (ends_ i).mp (by simp [colour,ex,ey])
      · exact (no i (by simp [c,colour,ex,ey])).elim
    have hc:=(Finset.card_le_card sub).trans Finset.card_le_two
    have h:=deep_degree A h9 hd adj
    omega
  have ey : ∃ i,c i=2 := by
    by_contra! no
    have sub : (Finset.univ.filter (fun i : Fin 9 => VoronoiAdjacent d y (site A h9 i)))⊆{P.first,P.second} := by
      intro i hi
      have e₂:=(Finset.mem_filter.mp hi).2
      by_cases e₁ : VoronoiAdjacent d x (site A h9 i)
      · simpa only [Finset.mem_insert,Finset.mem_singleton] using (ends_ i).mp (by simp [colour,e₁,e₂])
      · exact (no i (by simp [c,colour,e₁,e₂])).elim
    have hc:=(Finset.card_le_card sub).trans Finset.card_le_two
    have h:=deep_degree A h9 (hd.trans (Finset.pair_comm _ _)) (symm adj)
    omega
  refine ⟨?_,?_,?_,ex,ey⟩
  · intro i h h'
    have hi := (tips i).mp h
    have hj := (tips (i+1)).mp h'
    exact disjoint_ears A h9 hp (i-1) hi (by simpa only [tip_middle,Tip,tip_next] using hj)
  · intro i h h'
    exact compatible A hd (regular_face A h9 hd hu hn i (fun e=>h ((tips i).mpr e))
      (fun e=>h' ((tips (i+1)).mpr e)))
  · intro i h
    have e : Starts A h9 i := by simpa only [Tip,tip_next] using (tips (i+1)).mp h
    exact compatible A hd (skip_face A h9 hd hu hn hp i e)

theorem Ports.actual_chains {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hne : x≠y) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    sides (colour A (h9:=h9) x y) P.first P.second false ∨
    sides (colour A (h9:=h9) x y) P.first P.second true := by
  apply ordered (Fin.lt_def.mpr (by have := P.separated.1; omega))
    (Ports.end_colours A P hd (adjacent A h9 hd hne hu hn hp) hp)
  exact Ports.local_rule A P hd hne hu hn hp

def tipMask (c : Fin 9 → Colour) := B18.K9.Shell.NineShell.Links.maskOf (fun i => decide (c i=0))
def shapeOf (c : Fin 9 → Colour) (a b : Fin 9) : ClippedNinePorts.PortLinks.Shape := ⟨a,b,tipMask c⟩
def degreeOf (c : Fin 9 → Colour) (k : Colour) :=
  1+(Finset.univ.filter (fun i : Fin 9 => c i=k ∨ c i=3)).card

private def degreeCheck (c : Fin 9 → Colour) : Bool :=
  match ends c with
  | [a,b] =>
    let s:=shapeOf c a b
    decide ((sides c a b false →
      ClippedNinePorts.PortLinks.leftDegree s=degreeOf c 1 ∧
      ClippedNinePorts.PortLinks.rightDegree s=degreeOf c 2) ∧
      (sides c a b true →
      ClippedNinePorts.PortLinks.leftDegree s=degreeOf c 2 ∧
      ClippedNinePorts.PortLinks.rightDegree s=degreeOf c 1))
  | _ => true

private theorem degree_checked : ∀ c : Fin 9 → Colour,degreeCheck c=true := by native_decide

theorem side_degrees (c : Fin 9 → Colour) {a b : Fin 9} (hab : a<b)
    (he : ∀i,c i=3 ↔ i=a ∨ i=b) (h : localRule c) :
    let s:=shapeOf c a b
    (ClippedNinePorts.PortLinks.leftDegree s=degreeOf c 1 ∧ ClippedNinePorts.PortLinks.rightDegree s=degreeOf c 2) ∨
    (ClippedNinePorts.PortLinks.leftDegree s=degreeOf c 2 ∧ ClippedNinePorts.PortLinks.rightDegree s=degreeOf c 1) := by
  have eq : ends c=[a,b] := by
    rw [←ordered_ends _ _ hab]
    unfold ends; apply List.filter_congr; intro i _; simp only [he i]
  have hit:=degree_checked c
  rw [degreeCheck,eq] at hit
  obtain ⟨h0,h1⟩:=of_decide_eq_true hit
  exact (ordered hab he h).imp h0 h1

theorem actual_degree_values {x y : Fin 28} {h9 : A.rim.size=9} (hd : deepSites d={x,y}) (adj : VoronoiAdjacent d x y) :
    degreeOf (colour A (h9:=h9) x y) 1=(neighbors d x).card ∧
    degreeOf (colour A (h9:=h9) x y) 2=(neighbors d y).card := by
  let c:=colour A (h9:=h9) x y
  have hx : degreeOf c 1=(neighbors d x).card := by
    rw [degreeOf,deep_degree A h9 hd adj]
    congr 2
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold c colour
    split_ifs <;> simp_all
  have hy : degreeOf c 2=(neighbors d y).card := by
    rw [degreeOf,deep_degree A h9 (hd.trans (Finset.pair_comm _ _)) (symm adj)]
    congr 2
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold c colour
    split_ifs <;> simp_all
  exact ⟨hx,hy⟩

theorem Ports.true_degrees {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hne : x≠y) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    let s:=shapeOf (colour A (h9:=h9) x y) P.first P.second
    (ClippedNinePorts.PortLinks.leftDegree s=(neighbors d x).card ∧
      ClippedNinePorts.PortLinks.rightDegree s=(neighbors d y).card) ∨
    (ClippedNinePorts.PortLinks.leftDegree s=(neighbors d y).card ∧
      ClippedNinePorts.PortLinks.rightDegree s=(neighbors d x).card) := by
  let c:=colour A (h9:=h9) x y
  have adj:=adjacent A h9 hd hne hu hn hp
  have he:=Ports.end_colours A P hd adj hp
  have hab : P.first<P.second := by have := P.separated.1; exact Fin.lt_def.mpr (by omega)
  have eq : ends c=[P.first,P.second] := by
    rw [←ordered_ends _ _ hab]
    unfold ends
    apply List.filter_congr
    intro i _
    simp only [c,he i]
  have hit:=degree_checked c
  rw [degreeCheck,eq] at hit
  obtain ⟨hx,hy⟩:=actual_degree_values A (h9:=h9) hd adj
  obtain ⟨straight,reverse⟩:=of_decide_eq_true hit
  rcases Ports.actual_chains A P hd hne hu hn hp with hs|hs
  · obtain ⟨h0,h1⟩:=straight hs
    exact Or.inl ⟨h0.trans hx,h1.trans hy⟩
  · obtain ⟨h0,h1⟩:=reverse hs
    exact Or.inr ⟨h0.trans hy,h1.trans hx⟩

/-- The geometric port domain, including both upper degree bounds, follows
from the original faces and the physical separation of the two DDS ends. -/
theorem Ports.allowed_shape {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hne : x≠y) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    : ClippedNinePorts.PortLinks.allowed (shapeOf (colour A (h9:=h9) x y) P.first P.second) := by
  let c:=colour A (h9:=h9) x y
  have hadj:=adjacent A h9 hd hne hu hn hp
  have endc:=Ports.end_colours A P hd hadj hp
  have h₁:= (endc P.first).2 (Or.inl rfl)
  have h₂:= (endc P.second).2 (Or.inr rfl)
  have h4x:=interior_degree_at_least_four A.diagram.normalized hp x
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (by rw [hd]; simp : x∈deepSites d)).1)
  have h4y:=interior_degree_at_least_four A.diagram.normalized hp y
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (by rw [hd]; simp : y∈deepSites d)).1)
  refine ⟨P.separated.1,P.separated.2,?_,?_,?_,?_⟩
  · simp [shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf,h₁]
  · simp [shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf,h₂]
  · intro i
    have idx : Fin.ofNat 9 (i.val+1)=i+1 := by revert i; decide
    simp only [shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf,decide_eq_true_eq,decide_eq_false_iff_not,idx]
    intro h h'
    have hi:=(tip_colour A h9 hd hne hu hn hp i).mp h
    have hj:=(tip_colour A h9 hd hne hu hn hp (i+1)).mp h'
    exact disjoint_ears A h9 hp (i-1) hi (by simpa only [tip_middle,Tip,tip_next] using hj)
  · let s := shapeOf c P.first P.second
    have sep := P.separated
    have left : ClippedNinePorts.PortLinks.leftDegree s≤9 := by
      unfold ClippedNinePorts.PortLinks.leftDegree
      dsimp only [s,shapeOf]
      omega
    have right : ClippedNinePorts.PortLinks.rightDegree s≤9 := by
      unfold ClippedNinePorts.PortLinks.rightDegree
      dsimp only [s,shapeOf]
      omega
    rcases Ports.true_degrees A P hd hne hu hn hp with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨e.symm ▸ h4x,left,f.symm ▸ h4y,right⟩
    · exact ⟨e.symm ▸ h4y,left,f.symm ▸ h4x,right⟩

end
end DiskCovering.N28.Lower.B17.TwoDeep
