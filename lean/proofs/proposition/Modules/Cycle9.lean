import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from xor2k, Open Math Agents PR 179837.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle9

open Equiv Function

def table : Fin 9 → Fin 9 → Fin 9 := packedTable (Array.mk [0x8003004002007005006001000, 0x4005003008006007002001000, 0x6004000007008003002001005, 0x5001008000004003002006007, 0x2000001005004003007008006, 0x1002006005004008000007003, 0x3007006005000001008004002, 0x8007006001002000005003004, 0x8007002003001006004005000])
def inverse : Fin 9 → Fin 9 → Fin 9 := packedTable (Array.mk [0x8004002003006007005001000, 0x5003004007008006002001000, 0x4005008000007003002001006, 0x6000001008004003002007005, 0x1002000005004003008006007, 0x3001006005004000007008002, 0x2007006005001008000003004, 0x8007006002000001004005003, 0x8007003001002005006004000])
def distances : Fin 9 → Fin 9 → ℕ := lookupCell (Array.mk [0x3001005002004000000000, 0x3001005002004000000000000, 0x1005002004000000000000003, 0x5002004000000000000003001, 0x2004000000000000003001005, 0x4000000000000003001005002, 0x3001005002004, 0x3001005002004000, 0x3001005002004000000])
def root (v : Fin 9) : Fin 9 := ⟨(v.val+2)%9,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 9 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 9) : Fin 18 :=
  ⟨lookupCell (Array.mk [0x5004003002001000000000, 0xb00a009008007006000000000, 0xf00e00d00000c000000000004, 0x1100100601000000000000a003, 0x700c00200000000000f009005, 0x1000800000000000300e00b000, 0xd000000000009011004006002, 0xe00500a00c008001, 0x1100b00f01000d007000]) i j % 18,by omega⟩
def faceWalkTable : Fin 9 → Fin 9 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000000002, 0x1001000000000000002002, 0x1001001000000000002002002, 0x1001000000000001002002002, 0x1000000000001002001002002, 0x1001001002002002, 0x1001001002002002000])
def faceRepTable : Fin 18 → Fin 9 × Fin 9 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,4), (2,6), (2,7), (2,8), (3,5), (3,8)]
def faceCode (d : cycleCoArc 9) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 9) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 18) : cycleCoArc 9 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 9 × Fin 9) : Fin 9 × Fin 9 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 9) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 9) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 9 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 18 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 9 1 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

theorem minimum : cycleCoMinimum 9 1 := by
  refine ⟨realizes,?_⟩
  intro j hj
  have h := cycle_euler_lower (by decide) hj
  have he : cycleCoEuler 9 = 1 := by unfold cycleCoEuler; rw [Int.ceil_eq_iff]; norm_num
  rw [he] at h
  exact_mod_cast h

end Cycle9
