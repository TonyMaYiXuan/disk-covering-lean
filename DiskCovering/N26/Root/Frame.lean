module

public import DiskCovering.N26.Root.System

@[expose] public section

namespace DiskCovering.N26.Root

noncomputable section

def reflectX (p : Point) : Point := (p.1,-p.2)
def reflectY (p : Point) : Point := (-p.1,p.2)
def antipode (p : Point) : Point := (-p.1,-p.2)

def centersAtImpl (x : Variables) : Fin 26 → Point :=
  let q := quarter x
  (fun k => match k.val with
  | 0 => q.c0
  | 1 => q.c1
  | 2 => q.c2
  | 3 => q.c3
  | 4 => q.c4
  | 5 => reflectY q.c3
  | 6 => reflectY q.c2
  | 7 => reflectY q.c1
  | 8 => reflectY q.c0
  | 9 => antipode q.c1
  | 10 => antipode q.c2
  | 11 => antipode q.c3
  | 12 => reflectX q.c4
  | 13 => reflectX q.c3
  | 14 => reflectX q.c2
  | 15 => reflectX q.c1
  | 16 => q.c16
  | 17 => q.c17
  | 18 => q.c18
  | 19 => reflectY q.c17
  | 20 => reflectY q.c16
  | 21 => antipode q.c17
  | 22 => reflectX q.c18
  | 23 => reflectX q.c17
  | 24 => q.c24
  | _ => reflectY q.c24)
@[simp] theorem centersAtImpl_0 (x : Variables) : centersAtImpl x 0 = (quarter x).c0 := rfl
@[simp] theorem centersAtImpl_1 (x : Variables) : centersAtImpl x 1 = (quarter x).c1 := rfl
@[simp] theorem centersAtImpl_2 (x : Variables) : centersAtImpl x 2 = (quarter x).c2 := rfl
@[simp] theorem centersAtImpl_3 (x : Variables) : centersAtImpl x 3 = (quarter x).c3 := rfl
@[simp] theorem centersAtImpl_4 (x : Variables) : centersAtImpl x 4 = (quarter x).c4 := rfl
@[simp] theorem centersAtImpl_5 (x : Variables) : centersAtImpl x 5 = reflectY (quarter x).c3 := rfl
@[simp] theorem centersAtImpl_6 (x : Variables) : centersAtImpl x 6 = reflectY (quarter x).c2 := rfl
@[simp] theorem centersAtImpl_7 (x : Variables) : centersAtImpl x 7 = reflectY (quarter x).c1 := rfl
@[simp] theorem centersAtImpl_8 (x : Variables) : centersAtImpl x 8 = reflectY (quarter x).c0 := rfl
@[simp] theorem centersAtImpl_9 (x : Variables) : centersAtImpl x 9 = antipode (quarter x).c1 := rfl
@[simp] theorem centersAtImpl_10 (x : Variables) : centersAtImpl x 10 = antipode (quarter x).c2 := rfl
@[simp] theorem centersAtImpl_11 (x : Variables) : centersAtImpl x 11 = antipode (quarter x).c3 := rfl
@[simp] theorem centersAtImpl_12 (x : Variables) : centersAtImpl x 12 = reflectX (quarter x).c4 := rfl
@[simp] theorem centersAtImpl_13 (x : Variables) : centersAtImpl x 13 = reflectX (quarter x).c3 := rfl
@[simp] theorem centersAtImpl_14 (x : Variables) : centersAtImpl x 14 = reflectX (quarter x).c2 := rfl
@[simp] theorem centersAtImpl_15 (x : Variables) : centersAtImpl x 15 = reflectX (quarter x).c1 := rfl
@[simp] theorem centersAtImpl_16 (x : Variables) : centersAtImpl x 16 = (quarter x).c16 := rfl
@[simp] theorem centersAtImpl_17 (x : Variables) : centersAtImpl x 17 = (quarter x).c17 := rfl
@[simp] theorem centersAtImpl_18 (x : Variables) : centersAtImpl x 18 = (quarter x).c18 := rfl
@[simp] theorem centersAtImpl_19 (x : Variables) : centersAtImpl x 19 = reflectY (quarter x).c17 := rfl
@[simp] theorem centersAtImpl_20 (x : Variables) : centersAtImpl x 20 = reflectY (quarter x).c16 := rfl
@[simp] theorem centersAtImpl_21 (x : Variables) : centersAtImpl x 21 = antipode (quarter x).c17 := rfl
@[simp] theorem centersAtImpl_22 (x : Variables) : centersAtImpl x 22 = reflectX (quarter x).c18 := rfl
@[simp] theorem centersAtImpl_23 (x : Variables) : centersAtImpl x 23 = reflectX (quarter x).c17 := rfl
@[simp] theorem centersAtImpl_24 (x : Variables) : centersAtImpl x 24 = (quarter x).c24 := rfl
@[simp] theorem centersAtImpl_25 (x : Variables) : centersAtImpl x 25 = reflectY (quarter x).c24 := rfl
def centersAt (x : Variables) : Fin 26 → Point := centersAtImpl x

def anchorsAtImpl (x : Variables) : Fin 16 → Point :=
  let q := quarter x
  (fun k => match k.val with
  | 0 => q.q0
  | 1 => q.q1
  | 2 => q.q2
  | 3 => q.q3
  | 4 => reflectY q.q3
  | 5 => reflectY q.q2
  | 6 => reflectY q.q1
  | 7 => reflectY q.q0
  | 8 => antipode q.q0
  | 9 => antipode q.q1
  | 10 => antipode q.q2
  | 11 => antipode q.q3
  | 12 => reflectX q.q3
  | 13 => reflectX q.q2
  | 14 => reflectX q.q1
  | _ => reflectX q.q0)
@[simp] theorem anchorsAtImpl_0 (x : Variables) : anchorsAtImpl x 0 = (quarter x).q0 := rfl
@[simp] theorem anchorsAtImpl_1 (x : Variables) : anchorsAtImpl x 1 = (quarter x).q1 := rfl
@[simp] theorem anchorsAtImpl_2 (x : Variables) : anchorsAtImpl x 2 = (quarter x).q2 := rfl
@[simp] theorem anchorsAtImpl_3 (x : Variables) : anchorsAtImpl x 3 = (quarter x).q3 := rfl
@[simp] theorem anchorsAtImpl_4 (x : Variables) : anchorsAtImpl x 4 = reflectY (quarter x).q3 := rfl
@[simp] theorem anchorsAtImpl_5 (x : Variables) : anchorsAtImpl x 5 = reflectY (quarter x).q2 := rfl
@[simp] theorem anchorsAtImpl_6 (x : Variables) : anchorsAtImpl x 6 = reflectY (quarter x).q1 := rfl
@[simp] theorem anchorsAtImpl_7 (x : Variables) : anchorsAtImpl x 7 = reflectY (quarter x).q0 := rfl
@[simp] theorem anchorsAtImpl_8 (x : Variables) : anchorsAtImpl x 8 = antipode (quarter x).q0 := rfl
@[simp] theorem anchorsAtImpl_9 (x : Variables) : anchorsAtImpl x 9 = antipode (quarter x).q1 := rfl
@[simp] theorem anchorsAtImpl_10 (x : Variables) : anchorsAtImpl x 10 = antipode (quarter x).q2 := rfl
@[simp] theorem anchorsAtImpl_11 (x : Variables) : anchorsAtImpl x 11 = antipode (quarter x).q3 := rfl
@[simp] theorem anchorsAtImpl_12 (x : Variables) : anchorsAtImpl x 12 = reflectX (quarter x).q3 := rfl
@[simp] theorem anchorsAtImpl_13 (x : Variables) : anchorsAtImpl x 13 = reflectX (quarter x).q2 := rfl
@[simp] theorem anchorsAtImpl_14 (x : Variables) : anchorsAtImpl x 14 = reflectX (quarter x).q1 := rfl
@[simp] theorem anchorsAtImpl_15 (x : Variables) : anchorsAtImpl x 15 = reflectX (quarter x).q0 := rfl
def anchorsAt (x : Variables) : Fin 16 → Point := anchorsAtImpl x

def radius : ℝ := Real.sqrt (coordinates 2)
def configuration : Fin 26 → Point := centersAt coordinates

/-- The 26 centers of the optimal covering. -/
abbrev centers : Fin 26 → Point := configuration

def anchors : Fin 16 → Point := anchorsAt coordinates

theorem radius_nonneg : 0 ≤ radius := Real.sqrt_nonneg _

theorem radius_eq_at_unique_root {x : Variables} (hx : IsRoot x)
    (hu : ∀ y, IsRoot y → y = x) : radius = Real.sqrt (x 2) := by
  rw [radius,coordinates_eq_of_unique hx hu]

theorem configuration_eq_at_unique_root {x : Variables} (hx : IsRoot x)
    (hu : ∀ y, IsRoot y → y = x) : configuration = centersAt x := by
  rw [configuration,coordinates_eq_of_unique hx hu]

end
end DiskCovering.N26.Root
