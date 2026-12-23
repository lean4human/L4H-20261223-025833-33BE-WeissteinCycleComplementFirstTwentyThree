import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from AlbertYe2, Open Math Agents PR 185788.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle14

open Equiv Function

def table : Fin 14 → Fin 14 → Fin 14 := packedTable (Array.mk [0xd00a00600300c00500b009002008004007001000, 0x900300400500700b00a00d00800c006002001000, 0x700900800400d00a00000c00b006003002001005, 0x500800700600b00d00000100900400300200c00a, 0x800100900d00600000c00200500400300a00b007, 0xb00700200c00300100900600500400d00000a008, 0x100200d00800000c00700600500900a00400300b, 0xa00400000100500800700600c00300b00d009002, 0x300600100200900800700a00000d00c00b005004, 0x200000300a00900800100400700b00500c00d006, 0x400500b00a00900600d00300100200000800700c, 0x600c00b00a00400200300000d001009005008007, 0xd00c00b00000200300500800a007001006004009, 0xd00c00500700100400200b00300a008009006000])
def inverse : Fin 14 → Fin 14 → Fin 14 := packedTable (Array.mk [0xd00900700c00600400200b00800300a005001000, 0x600400800700d00500900300a00b00c002001000, 0x900600500800c00b00d00400000a003002001007, 0x800100900000500c00b00a00d004003002006007, 0xa00700100200b00d00000900500400300600c008, 0x300a00d00100700000c00600500400900b008002, 0xb00800000300400a00700600500200100c00d009, 0x200500300d00100800700600900c00400000a00b, 0x400300200600900800700c00100000d00a00b005, 0x100200400a00900800500000300600b00d00700c, 0x700000b00a00900200100800c00d006004005003, 0x500c00b00a00300100000d002009007008004006, 0xd00c00b00500000600400200700100800900300a, 0xd00c00600400200300a00100b008005007009000])
def distances : Fin 14 → Fin 14 → ℕ := lookupCell (Array.mk [0x500200600400900100300a008007000000000, 0x200a008005003007004001006009000000000000, 0x400200800a003009005001007000000000000006, 0xa008002005001009003006000000000000007004, 0x300700900200a004006000000000000001008005, 0x300a004009001007000000000000002005008006, 0x700100600a004000000000000003009002008005, 0x800200500900000000000000100300400700a006, 0x700900200000000000000a004006008001003005, 0x500700000000000000300900200a001006004008, 0x400000000000000700300800100500900600200a, 0x500800300100a006004009007002, 0xa001004008003009007005002006000, 0x200700a005008001003006004009000000])
def root (v : Fin 14) : Fin 14 := ⟨(v.val+2)%14,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 14 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 14) : Fin 51 :=
  ⟨lookupCell (Array.mk [0xa009008007006005004003002001000000000, 0x1501401301201101000f00e00d00c00b000000000, 0x1e01d01c01b01a019018017000016000000000005, 0x2500b02400102302202102001f00000000000e002, 0x2a02900c016028027002026000000000017014006, 0x1f02e02d00d02c00302b00000000002301c010000, 0x3103000402002602f00000000001700e01d015007, 0x1802b02103200f00000000002c029002005012009, 0x2702201902f00000000003001000602501b013003, 0x1101a02800000000002c00702302602401e00f00a, 0x3200800000000001b01202f02e02a02001600d001, 0x2d00000000002401300903101c02802101900c004, 0x2e00a03002901d02b01402201a00b008, 0x3102a01e02503201502d02701f018011000]) i j % 51,by omega⟩
def faceWalkTable : Fin 14 → Fin 14 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000000002, 0x1000001000000000000000000000000002003, 0x1001000000001000000000000002002002, 0x1000000001000001000000000000002002002002, 0x1001001000000000000001001002002002, 0x1001001000001000000000002002002001002002, 0x1001001001000000000002001001002002002002, 0x1001001000000000001001001002002002002002, 0x1001000000000001001002002002002002002002, 0x1000000000001001001002001002002002002002, 0x1001001001001002001002002002002, 0x1001001001002001002002002002002000])
def faceRepTable : Fin 51 → Fin 14 × Fin 14 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,4), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (3,5), (3,6), (3,7), (3,8), (3,9), (3,11), (3,13), (4,6), (4,8), (4,9), (4,12), (4,13), (5,7), (5,9), (5,11), (5,12), (6,8), (6,12), (6,13), (7,10)]
def faceCode (d : cycleCoArc 14) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 14) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 51) : cycleCoArc 14 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 14 × Fin 14) : Fin 14 × Fin 14 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 14) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 14) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 14 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 51 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 14 7 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

theorem minimum : cycleCoMinimum 14 7 := by
  refine ⟨realizes,?_⟩
  intro j hj
  have h := cycle_euler_lower (by decide) hj
  have he : cycleCoEuler 14 = 7 := by unfold cycleCoEuler; rw [Int.ceil_eq_iff]; norm_num
  rw [he] at h
  exact_mod_cast h

end Cycle14
