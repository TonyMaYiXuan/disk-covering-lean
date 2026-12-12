module

public import DiskCovering.N29.Lower.Classification.OriginalFourLink
public import DiskCovering.N29.Lower.Classification.OriginalDirectedFace
public import DiskCovering.N29.Lower.B18.TwoFans

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FourLink
open Geometry.Basic (cross length_nonneg length_sq vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem signed_polygon (a b c e z : Point) :
    2*(orient z a b+orient z b c+orient z c e+orient z e a)≤
      sqDist a b+sqDist b c+sqDist c e+sqDist e a := by
  have X := sq_nonneg (a.1-c.1-(b.2-e.2))
  have Y := sq_nonneg (a.2-c.2+(b.1-e.1))
  have U := sq_nonneg (a.1+c.1-b.1-e.1)
  have V := sq_nonneg (a.2+c.2-b.2-e.2)
  dsimp [orient,vsub,cross,sqDist]
  nlinarith only [X,Y,U,V]

private theorem quad (rev : Bool) (z : Point) (v : Fin 4→Point) :
    (∑ i : Fin 4,(if rev then -orient z (v i) (v (i+1)) else orient z (v i) (v (i+1)))/2)≤
    (∑ i : Fin 4,sqDist (v i) (v (i+1)))/4 := by
  have pos := signed_polygon (v 0) (v 1) (v 2) (v 3) z
  have neg := signed_polygon (v 0) (v 3) (v 2) (v 1) z
  cases rev <;> simp only [Fin.sum_univ_four,Bool.false_eq_true,ite_false,ite_true] <;>
    norm_num [orient,cross,vsub,sqDist] at pos neg ⊢ <;> nlinarith only [pos,neg]

def faceAt {n : ℕ} {F : FaceSet n} {z : Fin n} (J : Ordered F z) (i : Fin 4) : Finset (Fin n) :=
  {z,J.label i,J.label (i+1)}

/-- All four triangles of the actual ordered link, counted once. -/
theorem ordered_faces (D : PhysicalDiagram d mark r) {z : Fin n} (no : z∉positiveOwners d)
    (degree : (neighbors D.labels.1 z).card=4) (J : Ordered D.labels.1 z) :
    Function.Injective (faceAt J) ∧ Finset.univ.image (faceAt J)=D.labels.1.filter (fun F => z∈F) := by
  let u := J.label
  let f := faceAt J
  have before (i : Fin 4) : z≠u i := by
    intro eq
    have adj := J.adjacent i
    change u i ∈ neighbors D.labels.1 z at adj
    rw [← eq] at adj
    exact not_self D.labels.1 z adj
  have ne (i : Fin 4) : u i≠u (i+1) := u.injective.ne ((by decide : ∀ i : Fin 4,i≠i+1) i)
  have key : Function.Injective f := by
    have rem (i : Fin 4) : (f i).erase z={u i,u (i+1)} := by
      change ({z,u i,u (i+1)} : Finset (Fin n)).erase z = _
      simp [before i, before (i+1)]
    intro i j eq
    have pair : ({i,i+1}:Finset (Fin 4))={j,j+1} := by
      apply Finset.image_injective u.injective
      have erased := congrArg (fun F : Finset (Fin n) => F.erase z) eq
      change (f i).erase z=(f j).erase z at erased
      rw [rem i,rem j] at erased
      simpa only [Finset.image_insert,Finset.image_singleton] using erased
    exact (by decide : ∀ i j : Fin 4,({i,i+1}:Finset (Fin 4))={j,j+1} → i=j) i j pair
  have table : Finset.univ.image f=D.labels.1.filter (fun F => z∈F) := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_filter.mpr ⟨J.face i,by simp [f,faceAt]⟩
    · rw [Finset.card_image_of_injective _ key,Finset.card_univ,Fintype.card_fin,(original_degree D no).2,degree]
  exact ⟨key,table⟩

/-- The oriented quadrilateral bound before replacing its four actual
squared link lengths by the diameter bound. It holds for all coordinates
carried by the same selected and oriented face table. -/
theorem star_links (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (w : Fin n→Point)
    {z : Fin n} (no : z∉positiveOwners d) (degree : (neighbors D.labels.1 z).card=4) (J : Ordered D.labels.1 z) :
    (∑ f∈D.labels.1.filter (fun f => z∈f),raw a w f)≤(∑ i : Fin 4,sqDist (w (J.label i)) (w (J.label (i+1))))/4 := by
  let u := J.label
  let f := fun i : Fin 4 => ({z,u i,u (i+1)}:Finset (Fin n))
  have before (i : Fin 4) : z≠u i := by
    intro eq
    have adj := J.adjacent i
    change u i ∈ neighbors D.labels.1 z at adj
    rw [← eq] at adj
    exact not_self D.labels.1 z adj
  have ne (i : Fin 4) : u i≠u (i+1) := u.injective.ne ((by decide : ∀ i : Fin 4,i≠i+1) i)
  obtain ⟨key,table⟩ := ordered_faces D no degree J
  change Function.Injective f at key
  change Finset.univ.image f=D.labels.1.filter (fun t => z∈t) at table
  obtain ⟨rev,h0⟩ : ∃ rev,Directed a (f 0) rev z (u 0) := by
    have hf : f 0 ∈ D.labels.1 := J.face 0
    rcases either_dir a hf (before 0) (by simp [f]) (by simp [f]) with pos|neg
    · exact ⟨false,J.face 0,pos⟩
    · exact ⟨true,J.face 0,neg⟩
  have next (i : Fin 4) (h : Directed a (f i) rev z (u i)) : Directed a (f (i+1)) rev z (u (i+1)) :=
    neighbor_dir a (rotate_dir a (before i) (before (i+1)) (ne i) h).2
      (show f (i+1) ∈ D.labels.1 from J.face (i+1))
      (key.ne ((by decide : ∀ k : Fin 4,k≠k+1) i)) (before (i+1)).symm (by simp [f]) (by simp [f])
  have directed (i : Fin 4) : Directed a (f i) rev z (u i) := by
    fin_cases i
    · exact h0
    · exact next 0 h0
    · exact next 1 (next 0 h0)
    · exact next 2 (next 1 (next 0 h0))
  have cost (i : Fin 4) : raw a w (f i)=(if rev then -orient (w z) (w (u i)) (w (u (i+1))) else orient (w z) (w (u i)) (w (u (i+1))))/2 :=
    raw_dir a (before i) (before (i+1)) (ne i) (directed i)
  rw [←table,Finset.sum_image key.injOn]
  simp_rw [cost]
  exact quad rev (w z) (fun i => w (u i))

/-- Four distinct actual faces at any original nonowner of degree four
have total oriented area at most four times the true radius squared. -/
theorem star (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (a : Orientation D.labels) {z : Fin n} (no : z∉positiveOwners d) (degree : (neighbors D.labels.1 z).card=4) :
    (∑ f∈D.labels.1.filter (fun f => z∈f),raw a d f)≤4*r^2 := by
  obtain ⟨J⟩ := ordered D no degree
  let u := J.label
  have ne (i : Fin 4) : u i≠u (i+1) := u.injective.ne ((by decide : ∀ i : Fin 4,i≠i+1) i)
  have leg (i : Fin 4) : sqDist (d (u i)) (d (u (i+1)))≤(2*r)^2 := by
    have adjacent := adjacent_of_face (J.face i) (ne i) (by simp [u]) (by simp [u])
    have bound := edge_length D M.covering adjacent
    have v := pow_le_pow_left₀ (length_nonneg _) bound 2
    rw [length_sq] at v
    exact v
  have bound := star_links D a d no degree J
  have perimeter := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => leg i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at perimeter
  linarith only [bound,perimeter]

/-- The whole original owner polygon pays the degree-four deficit at the same radius. -/
theorem owner_cap (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    {z : Fin n} (no : z∉positiveOwners d) (degree : (neighbors D.labels.1 z).card=4) :
    (∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2)≤
      (((D.labels.1.card-4:ℕ):ℝ)*(faceCap:ℝ)+4)*r^2 := by
  let F := D.labels.1.filter (fun f => z∈f)
  have size : F.card=4 := (original_degree D no).2.trans degree
  have rem := strip_budget T M.covering (show F⊆D.labels.1 from Finset.filter_subset _ _)
  rw [size] at rem
  have each := star D M T no degree
  change (∑ f∈F,raw T d f)≤4*r^2 at each
  linarith only [rem,each]

end
end DiskCovering.N29.Lower.Classification.FourLink
