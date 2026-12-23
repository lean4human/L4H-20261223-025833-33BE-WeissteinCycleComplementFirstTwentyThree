import CyclePacked

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Rotation data adapted from AlbertYe2, Open Math Agents PR 185788.
   The proof checks the modified vertex tables and the face labels.
   The repository includes the Apache License, Version 2.0. -/

namespace Cycle11

open Equiv Function

def table : Fin 11 → Fin 11 → Fin 11 := packedTable (Array.mk [0xa007003002009008006004005001000, 0x700300600500400900a008002001000, 0x600500400a008000009003002001007, 0x500600100000a007004003002009008, 0x100200a009000005004003008006007, 0x800100000300600500400a009007002, 0x300000200700600500100900a008004, 0x200400800700600100300500000a009, 0x400900800700100a002000006003005, 0xa009008000003002007001004005006, 0xa009005001002003008006007004000])
def inverse : Fin 11 → Fin 11 → Fin 11 := packedTable (Array.mk [0xa006005009004002003008007001000, 0x400500300a008007006009002001000, 0x700400600000a009008003002001005, 0x600100000500900a004003002008007, 0x800700200000100500400300900a006, 0x300200a001006005004007000009008, 0x200300100700600500000a008004009, 0x100000800700600300900400a005002, 0x500900800700200000a001004006003, 0xa009008004000001002006005003007, 0xa009004002003008001005006007000])
def distances : Fin 11 → Fin 11 → ℕ := lookupCell (Array.mk [0x6002007005001004003000000000, 0x4007001005002006003000000000000, 0x5001007004006002000000000000003, 0x7005003001006000000000000004002, 0x6003005002000000000000004007001, 0x2006003000000000000001005007004, 0x2004000000000000006003001007005, 0x5000000000000003001002006004007, 0x3007001005002004006, 0x7001004006002005003000, 0x2007005003001004006000000])
def root (v : Fin 11) : Fin 11 := ⟨(v.val+2)%11,by omega⟩

theorem inv : ∀ v u, inverse v (table v u)=u := by decide +kernel
theorem injective : ∀ v, Function.Injective (table v) := table_inj_via_inverse table inverse inv

noncomputable def rotation := tableRotation table injective

theorem fixNonedges : ∀ v u, ¬ cycleCoEdge v u → table v u=u := by decide +kernel
theorem visitAllNeighbors : ∀ v u, cycleCoEdge v u → (table v)^[distances v u] (root v)=u := by decide +kernel
theorem rotation_ok : cycleCoRotation 11 rotation :=
  table_rotation_from_root table injective fixNonedges root distances visitAllNeighbors

def faceCodeTable (i j : Fin 11) : Fin 29 :=
  ⟨lookupCell (Array.mk [0x7006005004003002001000000000, 0xf00e00d00c00b00a009008000000000, 0x15014013000012011010000000000003, 0x1900800101801701600000000000d002, 0x1b01a01000200900000000001400f004, 0x1601101c00a00000000001800300e006, 0x1201700b000000000004019013009007, 0xc00500000000001801a00201500a000, 0x1c00000000001300601b00d01000b001, 0x1a00700e014017011008005, 0x1b01501901c00f01601200c000]) i j % 29,by omega⟩
def faceWalkTable : Fin 11 → Fin 11 → ℕ := lookupCell (Array.mk [0x0, 0x0, 0x1000000000000000000002, 0x1001000000000000000000002003, 0x1001001000000000002002002, 0x1001000001000000000002001002002, 0x1001001000000000001002002002002, 0x1001000000000001002002002002002, 0x1000000000001001002001002002002, 0x1001001001002002002002, 0x1001001002001002002002000])
def faceRepTable : Fin 29 → Fin 11 × Fin 11 := ![(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (2,4), (2,5), (2,6), (2,8), (2,9), (2,10), (3,5), (3,6), (3,7), (3,10), (4,9), (4,10), (5,8)]
def faceCode (d : cycleCoArc 11) := faceCodeTable d.val.1 d.val.2
def faceWalk (d : cycleCoArc 11) := faceWalkTable d.val.1 d.val.2
def faceRep (i : Fin 29) : cycleCoArc 11 :=
  ⟨faceRepTable i, (show ∀ a, cycleCoEdge (faceRepTable a).1 (faceRepTable a).2 by decide +kernel) i⟩

def walkStep (d : Fin 11 × Fin 11) : Fin 11 × Fin 11 :=
  (d.2,table d.2 d.1)

theorem walkStep_equiv (d : cycleCoArc 11) :
    (faceStep rotation rotation_ok d).val = walkStep d.val := rfl

theorem walkStep_power (k : ℕ) (d : cycleCoArc 11) :
    (((faceStep rotation rotation_ok)^k) d).val = (walkStep^[k]) d.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply,walkStep_equiv,ih,Function.iterate_succ_apply']

theorem faceCount :
    Nat.card (Quot (fun d e : cycleCoArc 11 => e.val=(d.val.2,rotation d.val.2 d.val.1))) = 29 := by
  apply faceWalk_card rotation_ok faceCode faceRep faceWalk
  · intro d
    exact (show ∀ u v, cycleCoEdge u v → faceCodeTable v (table v u)=faceCodeTable u v by decide +kernel) _ _ d.property
  · decide +kernel
  · intro d
    apply Subtype.ext
    rw [walkStep_power]
    exact (show ∀ u v, cycleCoEdge u v →
      (walkStep^[faceWalkTable u v]) (faceRepTable (faceCodeTable u v))=(u,v) by decide +kernel) _ _ d.property

theorem realizes : cycleCoRealizes 11 3 := by
  refine ⟨rotation,rotation_ok,?_⟩
  unfold cycleCoFaces
  rw [faceCount,cycle_no_isolated (by omega),connected_cycleCo (by omega),cycle_arc_card (by omega)]
  norm_num

theorem minimum : cycleCoMinimum 11 3 := by
  refine ⟨realizes,?_⟩
  intro j hj
  have h := cycle_euler_lower (by decide) hj
  have he : cycleCoEuler 11 = 3 := by unfold cycleCoEuler; rw [Int.ceil_eq_iff]; norm_num
  rw [he] at h
  exact_mod_cast h

end Cycle11
