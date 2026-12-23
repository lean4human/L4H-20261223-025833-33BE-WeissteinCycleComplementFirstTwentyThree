import CycleBound
import TenModel

open Equiv Function

theorem cycle_realizes_to_oma {n g : ℕ} (hn : 5 ≤ n) (hg : cycleCoRealizes n g) :
    OMA.S_oeis_a394083.HasEmbeddingGenus n g := by
  obtain ⟨s,hs,he⟩ := hg
  let r : Perm (OMA.S_oeis_a394083.Dart n) :=
    faceStep s hs * OMA.S_oeis_a394083.reversal n
  have hr (d : OMA.S_oeis_a394083.Dart n) : (r d).val=(d.val.1,s d.val.1 d.val.2) := rfl
  have r_pow (k : ℕ) (d : OMA.S_oeis_a394083.Dart n) :
      ((r^k) d).val=(d.val.1,((s d.val.1)^k) d.val.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply,hr,ih,pow_succ',Perm.mul_apply]
  have hrot : OMA.S_oeis_a394083.IsRotation r := by
    refine ⟨fun _ => rfl,?_⟩
    intro d e hde
    have hde' : cycleCoEdge d.val.1 e.val.2 := hde.symm ▸ e.property
    obtain ⟨k,hk⟩ := (hs.2 _ _ _ d.property hde').exists_nat_pow_eq
    have he' : (r^k) d = e := Subtype.ext (by rw [r_pow,hk,hde])
    have hh := (Perm.SameCycle.refl r d).pow_right (n := k)
    rwa [he'] at hh
  refine ⟨r,hrot,?_⟩
  have hrev : (OMA.S_oeis_a394083.reversal n)^2=1 := by
    apply Equiv.ext
    intro d
    rw [pow_two,Perm.mul_apply]
    rfl
  have hf : r * OMA.S_oeis_a394083.reversal n = faceStep s hs := by
    dsimp only [r]
    rw [mul_assoc,← pow_two,hrev,mul_one]
  have hc : OMA.S_oeis_a394083.faces r = cycleCoFaces n s := by
    unfold OMA.S_oeis_a394083.faces
    rw [hf,cycle_face_count hn hs]
  rw [hc]
  rw [cycle_arc_card hn,connected_cycleCo hn] at he
  have hp : 2 * (n*(n-3)/2) = n*(n-3) := by
    have hm : n*(n-3)%2=0 := by
      rw [Nat.mul_mod]
      rcases (show n%2=0 ∨ n%2=1 by omega) with h0|h1
      · simp [h0]
      · have h2 : (n-3)%2=0 := by omega
        simp [h2]
    omega
  have hp' : 2 * (↑(n*(n-3)/2 : ℕ) : ℤ) = (↑(n*(n-3) : ℕ) : ℤ) := by
    exact_mod_cast hp
  omega
