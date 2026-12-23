import CycleWitness

open Equiv Function


def rotationTable4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3]]

theorem rotationTable4_injective : ∀ v, Function.Injective (rotationTable4 v) := by
  intro v u w h
  exact (show ∀ v u w, rotationTable4 v u=rotationTable4 v w → u=w by decide +kernel) v u w h

noncomputable def rotation4 := tableRotation rotationTable4 rotationTable4_injective

theorem rotation4_valid : cycleCoRotation 4 rotation4 :=
  table_rotation_valid rotationTable4 rotationTable4_injective (by decide +kernel) (by decide +kernel)

def faceCodeTable4 : Fin 4 → Fin 4 → Fin 2 := ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, 0]]
def faceWalkTable4 : Fin 4 → Fin 4 → ℕ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]
def faceRepTable4 : Fin 2 → Fin 4 × Fin 4 := ![(0,2), (1,3)]
def faceCode4 (d : cycleCoArc 4) := faceCodeTable4 d.val.1 d.val.2
def faceWalk4 (d : cycleCoArc 4) := faceWalkTable4 d.val.1 d.val.2
def faceRep4 (i : Fin 2) : cycleCoArc 4 :=
  ⟨faceRepTable4 i, (show ∀ a, cycleCoEdge (faceRepTable4 a).1 (faceRepTable4 a).2 by decide +kernel) i⟩

def walkStep4 (d : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (d.2,rotationTable4 d.2 d.1)

theorem walkStep4_equiv (d : cycleCoArc 4) :
    (faceStep rotation4 rotation4_valid d).val = walkStep4 d.val := rfl

theorem walkStep4_power (k : ℕ) (d : cycleCoArc 4) :
    (((faceStep rotation4 rotation4_valid)^k) d).val = (walkStep4^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep4_equiv,ih,Function.iterate_succ_apply']

theorem faceCount4 :
    Nat.card (Quot (fun d e : cycleCoArc 4 => e.val=(d.val.2,rotation4 d.val.2 d.val.1))) = 2 := by
  apply faceWalk_card rotation4_valid faceCode4 faceRep4 faceWalk4
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable4 v (rotationTable4 v u)=faceCodeTable4 u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep4_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep4^[faceWalkTable4 u v]) (faceRepTable4 (faceCodeTable4 u v))=(u,v) by decide +kernel) _ _ d.property

theorem cycleCoRealizes4 : cycleCoRealizes 4 0 := by
  refine ⟨rotation4,rotation4_valid,?_⟩
  unfold cycleCoFaces
  rw [faceCount4, isolated_count4,cycleCoComponents4]

  have ha : Nat.card (cycleCoArc 4)=4 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [ha]
  norm_num

theorem cycleCoMinimum4 : cycleCoMinimum 4 0 := ⟨cycleCoRealizes4,fun _ _ => Nat.zero_le _⟩


def rotationTable5 : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 3, 2, 4], ![0, 1, 2, 4, 3], ![4, 1, 2, 3, 0], ![1, 0, 2, 3, 4], ![0, 2, 1, 3, 4]]

theorem rotationTable5_injective : ∀ v, Function.Injective (rotationTable5 v) := by
  intro v u w h
  exact (show ∀ v u w, rotationTable5 v u=rotationTable5 v w → u=w by decide +kernel) v u w h

noncomputable def rotation5 := tableRotation rotationTable5 rotationTable5_injective

theorem rotation5_valid : cycleCoRotation 5 rotation5 :=
  table_rotation_valid rotationTable5 rotationTable5_injective (by decide +kernel) (by decide +kernel)

def faceCodeTable5 : Fin 5 → Fin 5 → Fin 2 := ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]
def faceWalkTable5 : Fin 5 → Fin 5 → ℕ := ![![0, 0, 0, 0, 0], ![0, 0, 0, 3, 2], ![4, 0, 0, 0, 1], ![4, 1, 0, 0, 0], ![0, 2, 3, 0, 0]]
def faceRepTable5 : Fin 2 → Fin 5 × Fin 5 := ![(0,2), (0,3)]
def faceCode5 (d : cycleCoArc 5) := faceCodeTable5 d.val.1 d.val.2
def faceWalk5 (d : cycleCoArc 5) := faceWalkTable5 d.val.1 d.val.2
def faceRep5 (i : Fin 2) : cycleCoArc 5 :=
  ⟨faceRepTable5 i, (show ∀ a, cycleCoEdge (faceRepTable5 a).1 (faceRepTable5 a).2 by decide +kernel) i⟩

def walkStep5 (d : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (d.2,rotationTable5 d.2 d.1)

theorem walkStep5_equiv (d : cycleCoArc 5) :
    (faceStep rotation5 rotation5_valid d).val = walkStep5 d.val := rfl

theorem walkStep5_power (k : ℕ) (d : cycleCoArc 5) :
    (((faceStep rotation5 rotation5_valid)^k) d).val = (walkStep5^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep5_equiv,ih,Function.iterate_succ_apply']

theorem faceCount5 :
    Nat.card (Quot (fun d e : cycleCoArc 5 => e.val=(d.val.2,rotation5 d.val.2 d.val.1))) = 2 := by
  apply faceWalk_card rotation5_valid faceCode5 faceRep5 faceWalk5
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable5 v (rotationTable5 v u)=faceCodeTable5 u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep5_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep5^[faceWalkTable5 u v]) (faceRepTable5 (faceCodeTable5 u v))=(u,v) by decide +kernel) _ _ d.property

theorem cycleCoRealizes5 : cycleCoRealizes 5 0 := by
  refine ⟨rotation5,rotation5_valid,?_⟩
  unfold cycleCoFaces
  rw [faceCount5, cycle_no_isolated (by omega),connected_cycleCo (by omega)]

  rw [cycle_arc_card (by omega)]
  norm_num

theorem cycleCoMinimum5 : cycleCoMinimum 5 0 := ⟨cycleCoRealizes5,fun _ _ => Nat.zero_le _⟩


def rotationTable6 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 3, 4, 2, 5], ![0, 1, 2, 5, 3, 4], ![4, 1, 2, 3, 5, 0], ![5, 0, 2, 3, 4, 1], ![1, 2, 0, 3, 4, 5], ![0, 3, 1, 2, 4, 5]]

theorem rotationTable6_injective : ∀ v, Function.Injective (rotationTable6 v) := by
  intro v u w h
  exact (show ∀ v u w, rotationTable6 v u=rotationTable6 v w → u=w by decide +kernel) v u w h

noncomputable def rotation6 := tableRotation rotationTable6 rotationTable6_injective

theorem rotation6_valid : cycleCoRotation 6 rotation6 :=
  table_rotation_valid rotationTable6 rotationTable6_injective (by decide +kernel) (by decide +kernel)

def faceCodeTable6 : Fin 6 → Fin 6 → Fin 5 := ![![0, 0, 0, 1, 2, 0], ![0, 0, 0, 2, 3, 4], ![1, 0, 0, 0, 0, 3], ![2, 4, 0, 0, 0, 1], ![0, 2, 3, 0, 0, 0], ![0, 3, 1, 4, 0, 0]]
def faceWalkTable6 : Fin 6 → Fin 6 → ℕ := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![3, 0, 0, 0, 1, 2], ![3, 2, 0, 0, 0, 1], ![2, 1, 1, 0, 0, 0], ![0, 3, 2, 1, 0, 0]]
def faceRepTable6 : Fin 5 → Fin 6 × Fin 6 := ![(0,2), (0,3), (0,4), (1,4), (1,5)]
def faceCode6 (d : cycleCoArc 6) := faceCodeTable6 d.val.1 d.val.2
def faceWalk6 (d : cycleCoArc 6) := faceWalkTable6 d.val.1 d.val.2
def faceRep6 (i : Fin 5) : cycleCoArc 6 :=
  ⟨faceRepTable6 i, (show ∀ a, cycleCoEdge (faceRepTable6 a).1 (faceRepTable6 a).2 by decide +kernel) i⟩

def walkStep6 (d : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  (d.2,rotationTable6 d.2 d.1)

theorem walkStep6_equiv (d : cycleCoArc 6) :
    (faceStep rotation6 rotation6_valid d).val = walkStep6 d.val := rfl

theorem walkStep6_power (k : ℕ) (d : cycleCoArc 6) :
    (((faceStep rotation6 rotation6_valid)^k) d).val = (walkStep6^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep6_equiv,ih,Function.iterate_succ_apply']

theorem faceCount6 :
    Nat.card (Quot (fun d e : cycleCoArc 6 => e.val=(d.val.2,rotation6 d.val.2 d.val.1))) = 5 := by
  apply faceWalk_card rotation6_valid faceCode6 faceRep6 faceWalk6
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable6 v (rotationTable6 v u)=faceCodeTable6 u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep6_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep6^[faceWalkTable6 u v]) (faceRepTable6 (faceCodeTable6 u v))=(u,v) by decide +kernel) _ _ d.property

theorem cycleCoRealizes6 : cycleCoRealizes 6 0 := by
  refine ⟨rotation6,rotation6_valid,?_⟩
  unfold cycleCoFaces
  rw [faceCount6, cycle_no_isolated (by omega),connected_cycleCo (by omega)]

  rw [cycle_arc_card (by omega)]
  norm_num

theorem cycleCoMinimum6 : cycleCoMinimum 6 0 := ⟨cycleCoRealizes6,fun _ _ => Nat.zero_le _⟩


def rotationTable7 : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 1, 3, 4, 5, 2, 6], ![0, 1, 2, 4, 5, 6, 3], ![4, 1, 2, 3, 6, 0, 5], ![5, 6, 2, 3, 4, 1, 0], ![6, 0, 1, 3, 4, 5, 2], ![3, 0, 1, 2, 4, 5, 6], ![0, 2, 4, 1, 3, 5, 6]]

theorem rotationTable7_injective : ∀ v, Function.Injective (rotationTable7 v) := by
  intro v u w h
  exact (show ∀ v u w, rotationTable7 v u=rotationTable7 v w → u=w by decide +kernel) v u w h

noncomputable def rotation7 := tableRotation rotationTable7 rotationTable7_injective

theorem rotation7_valid : cycleCoRotation 7 rotation7 :=
  table_rotation_valid rotationTable7 rotationTable7_injective (by decide +kernel) (by decide +kernel)

def faceCodeTable7 : Fin 7 → Fin 7 → Fin 7 := ![![0, 0, 0, 1, 2, 3, 0], ![0, 0, 0, 4, 3, 0, 5], ![1, 0, 0, 0, 0, 5, 6], ![2, 3, 0, 0, 0, 1, 4], ![3, 0, 6, 0, 0, 0, 2], ![0, 5, 1, 3, 0, 0, 0], ![0, 4, 5, 2, 6, 0, 0]]
def faceWalkTable7 : Fin 7 → Fin 7 → ℕ := ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 3, 0], ![3, 0, 0, 0, 1, 2, 0], ![3, 2, 0, 0, 0, 1, 1], ![4, 2, 2, 0, 0, 0, 1], ![4, 3, 2, 1, 0, 0, 0], ![0, 2, 1, 2, 1, 0, 0]]
def faceRepTable7 : Fin 7 → Fin 7 × Fin 7 := ![(0,2), (0,3), (0,4), (0,5), (1,3), (1,6), (2,6)]
def faceCode7 (d : cycleCoArc 7) := faceCodeTable7 d.val.1 d.val.2
def faceWalk7 (d : cycleCoArc 7) := faceWalkTable7 d.val.1 d.val.2
def faceRep7 (i : Fin 7) : cycleCoArc 7 :=
  ⟨faceRepTable7 i, (show ∀ a, cycleCoEdge (faceRepTable7 a).1 (faceRepTable7 a).2 by decide +kernel) i⟩

def walkStep7 (d : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (d.2,rotationTable7 d.2 d.1)

theorem walkStep7_equiv (d : cycleCoArc 7) :
    (faceStep rotation7 rotation7_valid d).val = walkStep7 d.val := rfl

theorem walkStep7_power (k : ℕ) (d : cycleCoArc 7) :
    (((faceStep rotation7 rotation7_valid)^k) d).val = (walkStep7^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep7_equiv,ih,Function.iterate_succ_apply']

theorem faceCount7 :
    Nat.card (Quot (fun d e : cycleCoArc 7 => e.val=(d.val.2,rotation7 d.val.2 d.val.1))) = 7 := by
  apply faceWalk_card rotation7_valid faceCode7 faceRep7 faceWalk7
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable7 v (rotationTable7 v u)=faceCodeTable7 u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep7_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep7^[faceWalkTable7 u v]) (faceRepTable7 (faceCodeTable7 u v))=(u,v) by decide +kernel) _ _ d.property

theorem cycleCoRealizes7 : cycleCoRealizes 7 1 := by
  refine ⟨rotation7,rotation7_valid,?_⟩
  unfold cycleCoFaces
  rw [faceCount7, cycle_no_isolated (by omega),connected_cycleCo (by omega)]

  rw [cycle_arc_card (by omega)]
  norm_num
