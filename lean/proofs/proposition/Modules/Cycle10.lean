import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from xor2k, Open Math Agents PR 180002.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle10

open Equiv Function

def table : Fin 10 → Fin 10 → Fin 10 := packedTable (Array.mk [0x9005003004002007008006001000, 0x5003004009007008006002001000, 0x7006005000008009003002001004, 0x6000005001009004003002008007, 0x2001000009005004003008007006, 0x3002001006005004000007009008, 0x4001007006005000009008003002, 0x3008007006002001000009005004, 0x9008007002000006001005004003, 0x9008002003001006005004007000])
def inverse : Fin 10 → Fin 10 → Fin 10 := packedTable (Array.mk [0x9003004002008006007005001000, 0x6004005003009007008002001000, 0x4005009008007000003002001006, 0x5001000009007004003002006008, 0x6002001000005004003009008007, 0x1000002006005004009008007003, 0x3002007006005009001000008004, 0x2008007006001000009005004003, 0x9008007004002001000006003005, 0x9008001004003002006007005000])
def distances : Fin 10 → Fin 10 → ℕ := lookupCell (Array.mk [0x5003001006002004000000000, 0x2006004001003005000000000000, 0x1004002005003000000000000006, 0x1004006002000000000000003005, 0x1003005000000000000002004006, 0x2005000000000000003006001004, 0x3000000000000004002006001005, 0x5003001006004002, 0x4006003001005002000, 0x1004006003005002000000])
def root (v : Fin 10) : Fin 10 := ⟨(v.val+2)%10,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 10 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 10) : Fin 21 :=
  ⟨lookupCell (Array.mk [0x6005004003002001000000000, 0xc00b00a009008007000000000, 0x1101000f00e00d000000000000004, 0x1300700101200000000000000a006, 0x1400000800200000000001100c005, 0x900300d00000000001301000b000, 0x1200e00000000001400a004000002, 0xf00000000000b00500000d008001, 0x1000c00600e007003, 0x1401301101200f009000]) i j % 21,by omega⟩
def faceWalkTable : Fin 10 → Fin 10 → ℕ := lookupCell (Array.mk [0x0, 0x5000000000000000000000000000, 0x1000000000002, 0x1001000008000000000002002, 0x2001001000000000002002002, 0x1001001000000000002002002009, 0x1001000000000002001001004002, 0x1000000000001001007002002002, 0x3001001001002002002, 0x6001001001002002002000])
def faceRepTable : Fin 21 → Fin 10 × Fin 10 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,5), (2,6), (2,7), (2,8), (2,9), (3,6), (3,9), (4,9)]
def faceCode (d : cycleCoArc 10) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 10) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 21) : cycleCoArc 10 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 10) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 10) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 10 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 21 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 10 3 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

end Cycle10
