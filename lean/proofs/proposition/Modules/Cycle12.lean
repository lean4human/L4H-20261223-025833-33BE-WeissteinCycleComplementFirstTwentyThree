import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from xor2k, Open Math Agents PR 179837.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle12

open Equiv Function

def table : Fin 12 → Fin 12 → Fin 12 := packedTable (Array.mk [0xb00800400500a003009002007006001000, 0x700600300400500b00800900a002001000, 0x800500600a00900000700b003002001004, 0x500100700b00000800a004003002009006, 0x200700100600b00a005004003000008009, 0x900300000100200600500400b00a007008, 0x100400b00300700600500800000900a002, 0x400000200800700600100a00900500b003, 0x300200900800700400000100600b00500a, 0x600a00900800300200b000001007004005, 0xb00a009000004001002006005008003007, 0xb00a005002001009003007008004006000])
def inverse : Fin 12 → Fin 12 → Fin 12 := packedTable (Array.mk [0xb00700500a003002008009006004001000, 0x600300400500b00a007008009002001000, 0x400800700b00500900a000003002001006, 0x800500100600900000b00400300200a007, 0x700600000100a00800500400300b009002, 0x300200b00000100600500400a007008009, 0x900100200400700600500a00800000b003, 0x100400300800700600200b00000900500a, 0x200000900800700300100600b00a004005, 0x500a00900800200b000001007006003004, 0xb00a009002000004003007001005006008, 0xb00a006003004001009002005008007000])
def distances : Fin 12 → Fin 12 → ℕ := lookupCell (Array.mk [0x4007005003001006008002000000000, 0x3001008006004002005007000000000000, 0x1003006002005007004000000000000008, 0x8001003007004006000000000000002005, 0x3001006008002000000000000004007005, 0x4002005007000000000000003001008006, 0x5007004000000000000008001003006002, 0x4006000000000000002005008001003007, 0x2000000000000004007005003001006008, 0x3001008006004002005007, 0x8001003006002005007004000, 0x2005008001003007004006000000])
def root (v : Fin 12) : Fin 12 := ⟨(v.val+2)%12,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 12 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 12) : Fin 36 :=
  ⟨lookupCell (Array.mk [0x8007006005004003002001000000000, 0x1101000f00e00d00c00b00a009000000000, 0x18017016015014013012000000000000004, 0x1d01c00901b01a001019000000000010005, 0x2102000200a01f01e00000000001800f000, 0x1901202200300b00000000001c01400e007, 0x2300c01301e00000000002001b004011001, 0xd01f01a00000000001402100501600b008, 0x1500600000000001b00e01e01d01700a003, 0x2200000000001602300700f01a013009002, 0x1700802001c01f01001200c006, 0x2301d02101102201801901500d000]) i j % 36,by omega⟩
def faceWalkTable : Fin 12 → Fin 12 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000002, 0x1000000001000000000000002002, 0x1001000000000000000002002002, 0x1001000001001000000000002002002002, 0x1001001000000000002002001002002, 0x1001001000000000001002001002002002, 0x1001000000000001001002002002002002, 0x1000000000001002001001002002002002, 0x1001001001002001002002002, 0x1001001001002001002002002000])
def faceRepTable : Fin 36 → Fin 12 × Fin 12 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (3,5), (3,7), (3,8), (3,10), (3,11), (4,6), (4,7), (4,10), (4,11), (5,9), (6,11)]
def faceCode (d : cycleCoArc 12) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 12) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 36) : cycleCoArc 12 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 12 × Fin 12) : Fin 12 × Fin 12 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 12) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 12) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 12 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 36 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 12 4 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

theorem minimum : cycleCoMinimum 12 4 := by
  refine ⟨realizes,?_⟩
  intro j hj
  have h := cycle_euler_lower (by decide) hj
  have he : cycleCoEuler 12 = 4 := by unfold cycleCoEuler; rw [Int.ceil_eq_iff]; norm_num
  rw [he] at h
  exact_mod_cast h

end Cycle12
