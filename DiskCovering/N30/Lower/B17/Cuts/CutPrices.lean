module

public import DiskCovering.N30.Lower.B17.Cuts.CutOwners

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Cuts.CutPrices
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps hiding capFaces capChain insideSites outsideFaces coefficients cap_edge
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Classification.ShortSeparator (path)
open DiskCovering.N30.Lower.B17.Cuts.CutOwners DiskCovering.N30.Lower.B17.Cuts.CutGeometry
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def starts (i : Fin D.B) := ∃ f : ↑(layer D (Q D) 1),Ear D f.val i
def tag (i : Fin D.B) (h : starts D i) : Tag D:=⟨h.choose,i,h.choose_spec⟩
abbrev pair (i : Fin D.B) : Finset (Fin D.B):={i,N D i}

theorem same_start (A B : Tag D) (same : face D B.i=face D A.i) : B.i=A.i:=by
  have h:=tag_indices D A B.i same
  have n:=tag_indices D A (N D B.i) (B.link.same.trans same)
  rcases h with h|h
  · exact h
  · rw [h] at n
    rcases n with back|fixed
    · exact (A.link.distinct (congrArg (O D) back.symm)).elim
    · exact ((boundary_labels D (N D A.i)).2.2 (congrArg (O D) fixed.symm)).elim

theorem same_face (T : Tag D) {k : Fin D.B} (h : k∈pair D T.i) : face D k=face D T.i:=by
  rcases Finset.mem_insert.mp h with a|b
  · exact congrArg (face D) a
  · exact (congrArg (face D) (Finset.mem_singleton.mp b)).trans T.link.same

theorem separate {i j : Fin D.B} (hi : starts D i) (hj : starts D j) (ne : i≠j) :
    Disjoint (pair D i) (pair D j):=by
  apply Finset.disjoint_left.mpr
  intro k ki kj
  exact ne (same_start D (tag D j hj) (tag D i hi)
    ((same_face D (tag D i hi) ki).symm.trans (same_face D (tag D j hj) kj)))

theorem successor_off {i : Fin D.B} (h : starts D i) : ¬starts D (N D i):=by
  intro t
  have ne : i≠N D i:=fun e=>(boundary_labels D i).2.2 (congrArg (O D) e)
  exact Finset.disjoint_left.mp (separate D h t ne) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.mem_insert_self _ _)

theorem occurs (span : MixedSpan D) (root : InteriorVertex D.center) (j : Fin D.B) (pure : IsOwnerFace D (face D j)) :
    ∃i : Fin D.B,starts D i ∧ face D j=face D i:=by
  have p:=(pure_iff D _).mp pure
  rw [←all_ears D span root] at p
  obtain ⟨f,_,mem⟩:=Finset.mem_biUnion.mp p
  rcases (lists D span f).shape with ⟨i,_,_,empty⟩|⟨i,ear,_,one⟩
  · rw [empty] at mem;exact (Finset.notMem_empty _ mem).elim
  · rw [one,Finset.mem_singleton] at mem;exact ⟨i,⟨f,ear⟩,mem⟩

def assigned (j : Fin D.B) : D.Face:=if h : starts D j then (tag D j h).x.val else face D j

theorem injective (span : MixedSpan D) (root : InteriorVertex D.center) : Function.Injective (assigned D):=by
  intro i j h
  have fresh (T : Tag D) (k : Fin D.B) : face D k≠T.x.val:=
    fun eq=>single_no_ear D T.x.property eq T.link.pure T.link.linked
  by_cases hi : starts D i
  · by_cases hj : starts D j
    · simp only [assigned,dite_eq_left hi,dite_eq_left hj] at h
      let A:=tag D i hi;let B:=tag D j hj
      have linked : FaceLink D (face D B.i) A.x.val:=h.symm ▸ B.link.linked
      exact (same_start D A B (double_ear_unique D A.x.property A.link B.link.pure linked)).symm
    · simp only [assigned,dite_eq_left hi,dite_eq_right hj] at h;exact (fresh _ j h.symm).elim
  by_cases hj : starts D j
  · simp only [assigned,dite_eq_right hi,dite_eq_left hj] at h;exact (fresh _ i h).elim
  simp only [assigned,dite_eq_right hi,dite_eq_right hj] at h
  by_cases p : IsOwnerFace D (face D i)
  · obtain ⟨k,hk,ik⟩:=occurs D span root i p
    let A:=tag D k hk
    have left:=(tag_indices D A i ik).resolve_left (fun e=>hi (e.symm ▸ hk))
    have right:=(tag_indices D A j (h.symm.trans ik)).resolve_left (fun e=>hj (e.symm ▸ hk))
    exact left.trans right.symm
  · exact equal_owner_edge D h (Finset.not_subset.mp p)

theorem outside {a : Fin D.B} {k : ℕ} (C : Classification.ThreeEdge.Cut D a (path D a k)) (hk : k≤D.B)
    {j : Fin D.B} (off : j∉steps D a k) : assigned D j∈Classification.ThreeEdge.outsideFaces D C:=by
  have hf:=outside_edge_face D C hk off
  by_cases s : starts D j
  · rw [assigned,dite_eq_left s]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun inside=>(Finset.mem_sdiff.mp hf).2 ((tag_side D (tag D j s) C).mp inside)⟩
  · simpa only [assigned,dite_eq_right s] using hf

open scoped BigOperators
/-- Price every marked pair exactly once on the complementary original owner
arc. Disjointness of its two-edge families follows from the original ear
faces. The two sides cannot split a single ear. -/
theorem price {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) (hk : k≤D.B) (hU : D.rho<upperRadius) :
    let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
    (∑ j∈E,(unit*9.25*edgeTurn D j+faceFlux D (assigned D j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83):=by
  let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
  let T:=E.filter (starts D)
  let B:=fun i=>unit*9.25*edgeTurn D i+faceFlux D (assigned D i)-edgeCross D i
  let c:=unit*1.83
  let H:=T.biUnion (pair D)
  change (∑j∈E,B j)≤(E.card:ℝ)*c
  have sub : H⊆E:=by
    intro j hj;obtain ⟨i,hi,ji⟩:=Finset.mem_biUnion.mp hj
    obtain ⟨ei,start⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
    intro inArc
    have inside:=(boundary_face_side D P hk j).mpr inArc
    rw [same_face D (tag D i start) ji] at inside
    exact (Finset.mem_sdiff.mp ei).2 ((boundary_face_side D P hk i).mp inside)
  have dis : (T:Set (Fin D.B)).PairwiseDisjoint (pair D):=by
    intro i hi j hj ne
    exact separate D (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ne
  have two (i : Fin D.B) : i≠N D i:=fun e=>(boundary_labels D i).2.2 (congrArg (O D) e)
  have groups : (∑j∈H,B j)≤(H.card:ℝ)*c:=by
    have group (i : Fin D.B) (hi : i∈T) : (∑j∈pair D i,B j)≤((pair D i).card:ℝ)*c:=by
      have si:=(Finset.mem_filter.mp hi).2
      let A:=tag D i si
      have paid:=tag_price D A hU
      dsimp only [A,tag] at paid
      have same:=A.link.same
      dsimp only [A,tag] at same
      dsimp only [c]
      rw [Finset.sum_pair (two i),Finset.card_pair (two i),show ((2:ℕ):ℝ)=2 by norm_num]
      simp only [B,assigned,dite_eq_left si,dite_eq_right (successor_off D si),same,tag]
      linarith only [paid]
    have sum:=Finset.sum_le_sum (s:=T) (fun i hi=>group i hi)
    rw [←Finset.sum_biUnion dis,←Finset.sum_mul] at sum
    have count : (H.card:ℝ)=∑i∈T,((pair D i).card:ℝ):=by
      dsimp only [H];rw [Finset.card_biUnion dis,Nat.cast_sum]
    simpa only [count] using sum
  have rest : (∑j∈E\H,B j)≤((E\H).card:ℝ)*c:=by
    have indiv (j : Fin D.B) (hj : j∈E\H) : B j≤c:=by
      obtain ⟨inE,off⟩:=Finset.mem_sdiff.mp hj
      have notStart : ¬starts D j:=fun h=>off (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨inE,h⟩,Finset.mem_insert_self _ _⟩)
      have pay:=switch_payment D Classification.ThreeEdge.Price.boundaryTariff rfl (by norm_num [Classification.ThreeEdge.Price.boundaryTariff]) Classification.ThreeEdge.Price.paid_switch hU j
      have ord : unit*9.25*edgeTurn D j≤edgeCross D j-faceFlux D (face D j)+c:=by
        convert pay using 1 <;> norm_num [Classification.ThreeEdge.Price.boundaryTariff,unit,c]
      dsimp only [B];rw [assigned,dite_eq_right notStart];linarith only [ord]
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum indiv
  have balance:=Finset.sum_sdiff sub (f:=B)
  have count : ((E\H).card:ℝ)+(H.card:ℝ)=(E.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  linarith only [rest,groups,balance,congrArg (fun u : ℝ=>u*c) count]

theorem full {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m≤30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : MixedSpan M.diagram) : ShortCapacity M.diagram:=by
  let D:=M.diagram
  have hmD : D.m≤30:=hm
  have hbD : D.B=17 ∨ D.B=18:=hb
  intro a k P pos short
  have hshort : k+10≤D.B:=short
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have upper : D.B≤18:=by rcases hbD with h|h <;> omega
  have bill (l : ℕ) (ht : k+l=D.B):=allocated_budget D (assigned D) (injective D span M.root) P ht pos (by omega) (by omega) hU
    (fun _ h=>outside D P (by omega) h) (price D P (by omega) hU)
  by_contra! more
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩:=Finset.two_lt_card_iff.mp more
  have need:=three_inside_count D pos (by omega) P hx hy hz xy xz yz
  have faces : (Classification.ThreeEdge.outsideFaces D P).card+(Classification.ThreeEdge.capFaces D P).card=D.faces.card:=by
    rw [Classification.ThreeEdge.outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have total:=(diagram_faces D).2
  rcases hbD with b|b
  · let j : Fin 7:=⟨k-1,by omega⟩
    have eq : j.val+1=k:=by dsimp [j];omega
    have cert:=Classification.ThreeEdge.Price.shared_checked j;rw [eq] at cert
    have floor:=residual_of_boundary_bill D P 17 17 b hU pos (by omega) (by omega) cert (bill (17-k) (by omega))
    omega
  · let j : Fin 8:=⟨k-1,by omega⟩
    have eq : j.val+1=k:=by dsimp [j];omega
    have cert:=Classification.ThreeEdge.Price.eighteen_checked j;rw [eq] at cert
    have floor:=residual_of_boundary_bill D P 18 15 b hU pos (by omega) (by omega) cert (bill (18-k) (by omega))
    omega

theorem seventeen {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m ≤ 30) (hb : M.diagram.B = 17) :
    DiskCovering.N30.Lower.B17.Cuts.CutGeometry.ShortCapacity M.diagram :=
  full M hm (Or.inl hb) (Classification.ShortCaps.mixed_span_seventeen M.diagram hb hm
    (M.diagram.rho_lt.trans radius_lt_upperRadius))

end
end DiskCovering.N30.Lower.B17.Cuts.CutPrices
