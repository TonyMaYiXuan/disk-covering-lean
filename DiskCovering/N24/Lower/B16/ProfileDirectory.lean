module

public import DiskCovering.N24.Lower.B16.RoutedFans

@[expose] public section

namespace DiskCovering.N24.Lower.B16.ProfileDirectory
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile DiskCovering.N24.Lower.B16.RoutedFans

/-- All bounded compositions in actual fan order. -/
def comps : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,n,_ => if n=0 then [[]] else []
  | k+1,n,l => (List.range (n+1)).flatMap (fun i=>
      if Nat.ble l i then (comps k (n - i) l).map (fun tail => i :: tail) else [])

theorem in_comps (xs : List ℕ) (l : ℕ) (h : ∀ v∈xs,l≤v) : xs∈comps xs.length xs.sum l := by
  induction xs with
  | nil => simp [comps]
  | cons x xs ih =>
    have lb := h x List.mem_cons_self
    have rest := ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons,List.sum_cons,comps,List.mem_flatMap]
    refine ⟨x,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (Nat.ble_eq_true_of_le lb)]
    apply List.mem_map.mpr
    exact ⟨xs,by simpa using rest,rfl⟩

def encode : List ℕ → ℕ
  | [] => 0
  | x::xs => x+17*encode xs

def fits (t y : List ℕ) := (t.zip y).all (fun p=>p.2≤p.1)
def keys (e : ℕ) :=
  let ys:=comps 7 e 0
  (comps 7 (16-e) 1).flatMap (fun t=>(ys.filter (fits t)).map (fun y=>(encode t,encode y)))

theorem keys_complete {e : ℕ} (t y : List ℕ) (lt : t.length=7) (ly : y.length=7)
    (st : t.sum+e=16) (sy : y.sum=e) (positive : ∀ v∈t,1≤v) (bounded : fits t y=true) :
    (encode t,encode y)∈keys e := by
  have ht:=in_comps t 1 positive
  have hy:=in_comps y 0 (fun _ _=>Nat.zero_le _)
  rw [lt,show t.sum=16-e by omega] at ht
  rw [ly,sy] at hy
  exact List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,bounded⟩,rfl⟩⟩

def outcome (f : Family) (r : Row) : Prop := DiskCovering.N24.Lower.B16.Profile.check f r=true ∧
  (r.priceID=0 → ∀ k,k<width f r → ∃ a t,terminal a.kind a.row=some t ∧ Fits f r k a t)

def familyFacts (f : Family) (rs : List Row) : Prop := ∀ r∈rs,outcome f r

theorem localFacts {f rs} (ok : rs.all (DiskCovering.N24.Lower.B16.Profile.check f)=true)
    (h : ∀ p∈rs,p.priceID=0 → ∀ k,k<width f p → ∃ a t,terminal a.kind a.row=some t ∧ Fits f p k a t) :
    familyFacts f rs := fun r hr=>⟨List.all_eq_true.mp ok r hr,h r hr⟩

theorem appendFacts {f a b} (ha : familyFacts f a) (hb : familyFacts f b) : familyFacts f (a++b) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem locate {f rows} (facts : familyFacts f rows)
    (keyed : rows.map (fun r=>(r.t,r.y))=keys f.ears) (t y : List ℕ)
    (lt : t.length=7) (ly : y.length=7) (st : t.sum+f.ears=16)
    (sy : y.sum=f.ears) (hp : ∀ v∈t,1≤v) (hy : fits t y=true) :
    ∃ r,r.t=encode t ∧ r.y=encode y ∧ outcome f r := by
  have member:=keys_complete t y lt ly st sy hp hy
  rw [←keyed] at member
  obtain ⟨r,hr,eq⟩:=List.mem_map.mp member
  refine ⟨r,congrArg Prod.fst eq,congrArg Prod.snd eq,facts r hr⟩

end DiskCovering.N24.Lower.B16.ProfileDirectory
