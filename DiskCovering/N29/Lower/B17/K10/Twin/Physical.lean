module

public import DiskCovering.N29.Lower.B17.K10.Twin.Atlas
public import DiskCovering.N29.Lower.B17.K10.Twin.Rays
public import DiskCovering.N29.Lower.B17.K10.Original

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner Pair RatioSector TwoEarChords far inner ratio scaled_injective testR)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (central ordered sector)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (aligned checked high)
open Geometry.Basic (length length_vsub_swap vsub)

open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def sites (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) :=
  (Central.Classification.SeventeenCentral.Catalog.embedding t.pose).trans (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose)

structure Drawn (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (x y : Fin n) : Prop where
  near : sites C t 10=x
  far : sites C t 11=y
  key : t.key=C.key
  ordered : length (scaled d x)≤length (scaled d y)
  short : length (scaled d x)<43/50
  leg : length (vsub (scaled d y) (scaled d x))≤2
  pair : Pair d D.labels.1 x y
  central : (t.central.image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding t.pose)))=stars C.key
  witnesses : ∀ f∈t.central,∃ w,inUnitDisk w ∧
    ∀ i∈f,sqDist (d (sites C t i)) w≤r^2 ∧ ∀ j : Fin n,sqDist w (d (sites C t i))≤sqDist w (d j)

def RayCosts (d : Fin n→Point) (x y : Fin n) : Prop:=
  let X:=scaled d x
  let Y:=scaled d y
  ∀ s∈Ray.bank,s.bounds.contains (ratio X (vsub Y X)) → length (vsub Y X)≤(s.upper:ℝ)

theorem two_site_disk (inner : Inner D Q) {x y : Fin n}
    (deep : Q\shell Q (positiveOwners d) D.labels.1={x,y}) :
    ∀ w : Point,length w≤(testR:ℝ) → sqDist w (scaled d x)<1 ∨ sqDist w (scaled d y)<1 :=by
  obtain ⟨a,b,_,ab,_,_,_,_,covered,_⟩:=inner
  have labels : ({a,b}:Finset (Fin n))={x,y}:=ab.symm.trans deep
  have who {j : Fin n} (h : j∈({a,b}:Finset (Fin n))) : j=x ∨ j=y:=by
    rw [labels] at h;simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  intro w disk
  rcases covered w disk with aHit|bHit
  · rcases who (Finset.mem_insert_self _ _) with same|same
    · exact Or.inl (same ▸ aHit)
    · exact Or.inr (same ▸ aHit)
  · rcases who (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) with same|same
    · exact Or.inl (same ▸ bHit)
    · exact Or.inr (same ▸ bHit)

def Dispatch (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) :=
  (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=5) ∨ ∃ t∈bank,∃ x y : Fin n,
    x≠y ∧ Q\shell Q (positiveOwners d) D.labels.1={x,y} ∧
    RatioSector D x y ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.ActualRows D x y ∧ TwoEarChords D x y ∧ RayCosts d x y ∧ Drawn C t x y

attribute [local irreducible] Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model in
theorem from_original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (inner : Inner D Q)
    (adjacent : Adjacent D Q) (two : (origins D hb).card=2) : Dispatch C := by
  obtain ⟨x,y,ne,deep,pair,adj,_,_,_,_,_,five,sector,ratio,chord,_⟩:=adjacent
  let label:=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose
  have bounds (i : Fin 12) (hi : 10≤ i.val) : 5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key i ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key i≤7:=by
    obtain ⟨inside,degree⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner i hi
    have lo:=five hb two _ (deep ▸ inside)
    have top:=C.degrees _ inside
    rw [degree];omega
  have u:=bounds 10 (by decide)
  have v:=bounds 11 (by decide)
  have lower : 5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key:=le_min u.1 v.1
  have upper : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7:=max_le u.2 v.2
  by_cases middle : 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key
  · have left := (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner 10 (by decide)).1
    have right :=(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner 11 (by decide)).1
    change label 10∈_ at left
    change label 11∈_ at right
    rw [deep] at left right
    simp only [Finset.mem_insert,Finset.mem_singleton] at left right
    have distinct : label 10≠label 11:=label.injective.ne (by decide)
    have aligned : ∃ b : Bool,label (if b then 11 else 10)=x ∧ label (if b then 10 else 11)=y:=by
      rcases left with lx|ly <;> rcases right with rx|ry
      · exact (distinct (lx.trans rx.symm)).elim
      · exact ⟨false,lx,ry⟩
      · exact ⟨true,rx,ly⟩
      · exact (distinct (ly.trans ry.symm)).elim
    obtain ⟨b,bx,by'⟩:=aligned
    have present:=complete.2 C.key b lower upper middle
    cases h:locate C.key b with
    | none=>simp [h] at present
    | some t=>
      let keyMatch : Ticket → Bool := fun row => decide (row.key = C.key ∧ row.swap = b)
      have found : bank.find? keyMatch = some t := h
      have mem := List.mem_of_find?_eq_some found
      have foundMatch : keyMatch t = true := List.find?_some (p := keyMatch) found
      have matched : decide (t.key = C.key ∧ t.swap = b) = true := foundMatch
      obtain ⟨key,swap⟩ := of_decide_eq_true matched
      have verified := List.all_eq_true.mp all_checked t mem
      unfold Ticket.ok at verified
      have checked := of_decide_eq_true verified
      have same : t.moved=stars C.key:=key ▸ checked.2.2.2.2
      have names : (∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.permute p 10=(if p.2.2 then 11 else 10) ∧
        Central.Classification.SeventeenCentral.Catalog.permute p 11=(if p.2.2 then 10 else 11)):=by decide
      have near : sites C t 10=x:=by
        change label (Central.Classification.SeventeenCentral.Catalog.permute t.pose 10)=x
        rw [(names t.pose).1,show t.pose.2.2=b from swap];exact bx
      have far : sites C t 11=y:=by
        change label (Central.Classification.SeventeenCentral.Catalog.permute t.pose 11)=y
        rw [(names t.pose).2,show t.pose.2.2=b from swap];exact by'
      have legs : length (vsub (scaled d y) (scaled d x))≤2:=by
        rw [length_vsub_swap];exact edge_legs D M.covering cap adj
      have gains : RayCosts d x y:=fun s hit w=>Ray.cap s
        (List.all_eq_true.mp Ray.verified.2.1 s hit) ((scaled_injective M).ne ne) legs (two_site_disk inner deep) w
      refine Or.inr ⟨t,mem,x,y,ne,deep,sector,ratio,chord,gains,near,far,key,pair.1,pair.2.2.1,legs,pair,same,?_⟩
      intro f star
      have belongs : f.map (Central.Classification.SeventeenCentral.Catalog.embedding t.pose)∈stars C.key:=same ▸ Finset.mem_image_of_mem _ star
      have model:= (Finset.mem_filter.mp belongs).1
      have physical:=Finset.mem_image_of_mem (fun f : Finset (Fin 12)=>f.map label) model
      have transport : (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key).image (fun f => f.map label) = onBlock D.labels.1 Q := by
        simpa only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model, Central.Classification.SeventeenCentral.Network.wordAt, label] using Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key C.pose C.agrees
      rw [transport] at physical
      obtain ⟨w,unit,legs⟩:=D.face_rods cover (Finset.mem_filter.mp physical).1
      refine ⟨w,unit,fun i hit=>legs _ ?_⟩
      exact Finset.mem_map.mpr ⟨_,Finset.mem_map.mpr ⟨i,hit,rfl⟩,rfl⟩
  · have bound : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key:=
      (min_le_left _ _).trans (le_max_left _ _)
    exact Or.inl ⟨by omega,by omega⟩
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
