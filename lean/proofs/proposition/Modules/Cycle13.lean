import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from AlbertYe2, Open Math Agents PR 185788.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle13

open Equiv Function

def table : Fin 13 → Fin 13 → Fin 13 := packedTable (Array.mk [0xc00400600700300500b00200800900a001000, 0x500300c00b00600400900800a007002001000, 0x800700000600400a00c00900b003002001005, 0x700900500000c00100a00b004003002006008, 0x600200100c00a00900000500400300800700b, 0x900300800200100b00600500400a00000c007, 0x200000300100b00700600500c00400900800a, 0xa00500200400800700600000100c00b003009, 0x300600400900800700100a00200000c00500b, 0x400100a00900800000200c00700b005006003, 0x100b00a00900500c000003008006007004002, 0xc00b00a003001002008007000005004009006, 0xc00b00700500200300400100900800600a000])
def inverse : Fin 13 → Fin 13 → Fin 13 := packedTable (Array.mk [0xc00600200300400900a00700b008005001000, 0xa00900400600500300800c00700b002001000, 0x600400700500c00b00900000800300200100a, 0x800500600b00000c00100a004003002007009, 0x900000800700200100c00500400300b00a006, 0x100700300c00a00000600500400b009008002, 0x400800000200100700600500300a00c00900b, 0x300200c00000800700600b00900100a004005, 0x200000500900800700b00100a00c004006003, 0x500300a00900800400100200c00000600b007, 0x700b00a00900400200300800100500000c006, 0xc00b00a001006005000003002009007008004, 0xc00b00100400300a002009006007008005000])
def distances : Fin 13 → Fin 13 → ℕ := lookupCell (Array.mk [0x3001007005008002009004006000000000, 0x4009003008006001007005002000000000000, 0x8001003006009002007005000000000000004, 0x5001009002004006008000000000000007003, 0x9002005008004007000000000000003006001, 0x6001003007004000000000000002008005009, 0x6001003008000000000000005004007009002, 0x4007005000000000000008001003006002009, 0x3006000000000000007009001004002008005, 0x5000000000000007002004006009003001008, 0x3009006004002005008001007, 0x4002007001006009005008003000, 0x1008004002006009007003005000000])
def root (v : Fin 13) : Fin 13 := ⟨(v.val+2)%13,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 13 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 13) : Fin 42 :=
  ⟨lookupCell (Array.mk [0x9008007006005004003002001000000000, 0x1201101000f00e00d00c00b00a006000000000, 0x1a019018017016015014000013000000000008, 0x2001f01e01d00101c00601b00000000000d007, 0x2400202302201300a021000000000019010006, 0xb02701b02602500300000000001f01700e000, 0x2102800401400c00000000000601e01a00f009, 0x1c01502900500000000002702200d01800a003, 0x1600602500000000002800e02302001300c001, 0x2601d00000000002200f017024007014011005, 0x2900000000002301801e02501001b008012004, 0x1102802700901f01901d015006002, 0x1202402002901a02602101c01600b000]) i j % 42,by omega⟩
def faceWalkTable : Fin 13 → Fin 13 → ℕ := lookupCell (Array.mk [0x0, 0x3000000000, 0x1000000000000002, 0x1000004000000000000002002, 0x1000000001001000000000000002002006, 0x1000001000000001000000000002002002002, 0x1000001001001000000000005002002002002, 0x1001000001000000000002002001002002002, 0x1001001000000000002001002002002002002, 0x1001000000000001001001002001002002002, 0x1000000000001001001002001002001002002, 0x1001001001001001002002002002, 0x1001001002001002002002002002000])
def faceRepTable : Fin 42 → Fin 13 × Fin 13 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (2,4), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (3,5), (3,7), (3,9), (3,10), (3,11), (3,12), (4,6), (4,9), (4,10), (4,12), (5,8), (5,9), (5,11), (6,11), (7,10)]
def faceCode (d : cycleCoArc 13) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 13) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 42) : cycleCoArc 13 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 13 × Fin 13) : Fin 13 × Fin 13 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 13) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 13) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 13 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 42 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 13 6 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

theorem minimum : cycleCoMinimum 13 6 := by
  refine ⟨realizes,?_⟩
  intro j hj
  have h := cycle_euler_lower (by decide) hj
  have he : cycleCoEuler 13 = 6 := by unfold cycleCoEuler; rw [Int.ceil_eq_iff]; norm_num
  rw [he] at h
  exact_mod_cast h

end Cycle13
