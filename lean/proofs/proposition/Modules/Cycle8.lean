import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from xor2k, Open Math Agents PR 180002.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle8

open Equiv Function

def table : Fin 8 → Fin 8 → Fin 8 := packedTable (Array.mk [0x7004002003005006001000, 0x5004003007006002001000, 0x4000007006003002001005, 0x6001000004003002005007, 0x2005004003007006001, 0x2006005004001000007003, 0x7006005001000004003002, 0x7006001002004005003000])
def inverse : Fin 8 → Fin 8 → Fin 8 := packedTable (Array.mk [0x7002003006004005001000, 0x4003007006005002001000, 0x5004000007003002001006, 0x7001004003002006005, 0x2001005004003006000007, 0x1006005004000007003002, 0x7006005002001000004003, 0x7006002003001004005000])
def distances : Fin 8 → Fin 8 → ℕ := lookupCell (Array.mk [0x1004002003000000000, 0x3001004002000000000000, 0x4001003000000000000002, 0x2003000000000000004001, 0x2000000000000001004003, 0x3001004002, 0x2004001003000, 0x4002001003000000])
def root (v : Fin 8) : Fin 8 := ⟨(v.val+2)%8,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 8 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 8) : Fin 12 :=
  ⟨lookupCell (Array.mk [0x4003002001000000000, 0x2008007006005000000000, 0xb00a000009000000000004, 0x1002005000000000008003, 0x900600000000000a002001, 0x700000000000300b005000, 0xa008004006002, 0xb001002009007000]) i j % 12,by omega⟩
def faceWalkTable : Fin 8 → Fin 8 → ℕ := lookupCell (Array.mk [0x0, 0x2000000000000000000000, 0x1000000000000002, 0x1004001000000000002002, 0x1001000000000002001003, 0x1000000000001002002002, 0x1001001002005, 0x1002003002002000])
def faceRepTable : Fin 12 → Fin 8 × Fin 8 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (1,3), (1,4), (1,5), (1,6), (2,4), (2,6), (2,7)]
def faceCode (d : cycleCoArc 8) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 8) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 12) : cycleCoArc 8 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 8) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 8) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 8 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 12 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 8 1 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

theorem minimum : cycleCoMinimum 8 1 := by
  refine ⟨realizes,?_⟩
  intro j hj
  have h := cycle_euler_lower (by decide) hj
  have he : cycleCoEuler 8 = 1 := by unfold cycleCoEuler; rw [Int.ceil_eq_iff]; norm_num
  rw [he] at h
  exact_mod_cast h

end Cycle8
