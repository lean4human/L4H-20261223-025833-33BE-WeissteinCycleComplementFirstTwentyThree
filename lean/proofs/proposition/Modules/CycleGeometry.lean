import Target
import Mathlib.Tactic

open Equiv Function

theorem cycleCoEdge.symm {n : ℕ} {a b : Fin n} (h : cycleCoEdge a b) :
    cycleCoEdge b a := ⟨h.1.symm,h.2.2,h.2.1⟩

theorem edge_preserve {n : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : cycleCoRotation n s) (v u : Fin n) :
    cycleCoEdge v (s v u) ↔ cycleCoEdge v u := by
  constructor
  · intro hs
    by_contra hu
    exact hu ((h.1 _ _ hu) ▸ hs)
  · intro hu
    by_contra hs
    have he : s v u = u := (s v).injective (h.1 _ _ hs)
    exact hs (by rwa [he])

def faceStep {n : ℕ} (s : Fin n → Equiv.Perm (Fin n))
    (h : cycleCoRotation n s) : Equiv.Perm (cycleCoArc n) where
  toFun d := ⟨(d.val.2,s d.val.2 d.val.1), (edge_preserve h _ _).2 d.property.symm⟩
  invFun d := ⟨((s d.val.1).symm d.val.2,d.val.1), ((edge_preserve h _ _).1 (by simpa using d.property)).symm⟩
  left_inv d := by apply Subtype.ext; simp
  right_inv d := by apply Subtype.ext; simp

theorem sameFace_iff {n : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : cycleCoRotation n s) (d e : cycleCoArc n) :
    Quot.mk (fun x y : cycleCoArc n => y.val = (x.val.2,s x.val.2 x.val.1)) d =
      Quot.mk _ e ↔ (faceStep s h).SameCycle d e := by
  let R := fun x y : cycleCoArc n => y.val = (x.val.2,s x.val.2 x.val.1)
  let f := faceStep s h
  constructor
  · intro he
    change Quot.mk R d = Quot.mk R e at he
    have heq := Quot.eqvGen_exact he
    clear he
    induction heq with
    | rel x y hr =>
      have hh : f x = y := Subtype.ext hr.symm
      rw [← hh]
      exact (Perm.SameCycle.refl _ _).apply_right
    | refl x => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro he
    let : Finite (cycleCoArc n) := Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨k,hk⟩ := he.exists_nat_pow_eq
    change (f^k) d = e at hk
    subst e
    clear he
    change Quot.mk R d = Quot.mk R ((f^k) d)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (Quot.sound rfl)

noncomputable def faceClassEquiv {n : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : cycleCoRotation n s) :
    Quot (fun d e : cycleCoArc n => e.val = (d.val.2,s d.val.2 d.val.1)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (faceStep s h)) :=
  Equiv.ofBijective
    (Quot.lift (fun d => Quotient.mk _ d)
      (fun d e he => Quotient.sound ((sameFace_iff h d e).1 (Quot.sound he))))
    ⟨fun q r => Quot.inductionOn q (fun d => Quot.inductionOn r (fun e he =>
      (sameFace_iff h d e).2 (Quotient.exact he))), fun q => ⟨Quot.mk _ q.out,q.out_eq⟩⟩

theorem connected_cycleCo {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (Quot (@cycleCoEdge n)) = 1 := by
  have witness : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,?_⟩
  · intro x y
    induction x using Quot.inductionOn with | h a =>
    induction y using Quot.inductionOn with | h b =>
    by_cases h : a = b
    · rw [h]
    by_cases hab : cycleCoEdge a b
    · exact Quot.sound hab
    have predsucc (a b : Fin n) : (a.val+1)%n=b.val → (b.val+1)%n ≠ a.val := by
      intro ha hb
      have he (v : Fin n) : (v.val+1)%n=if v.val+1<n then v.val+1 else 0 := by
        split
        · exact Nat.mod_eq_of_lt (by assumption)
        · have hv := v.isLt
          have hz : v.val+1=n := by omega
          simp [hz]
      rw [he] at ha hb
      split_ifs at ha hb <;> omega
    have bridge (a b : Fin n) (hab : (a.val+1)%n=b.val) :
        ∃ c : Fin n, cycleCoEdge a c ∧ cycleCoEdge b c := by
      let an : Fin n := ⟨(a.val+1)%n,Nat.mod_lt _ (by omega)⟩
      let bn : Fin n := ⟨(b.val+1)%n,Nat.mod_lt _ (by omega)⟩
      let ap : Fin n := ⟨(a.val+n-1)%n,Nat.mod_lt _ (by omega)⟩
      have hpred : (ap.val+1)%n=a.val := by
        change (((a.val+n-1)%n)+1)%n=a.val
        rw [Nat.mod_add_mod,show a.val+n-1+1=a.val+n by omega,Nat.add_mod, Nat.mod_self]
        simp [Nat.mod_eq_of_lt a.isLt]
      let S : Finset (Fin n) := {ap,a,an,bn}
      have hS : S.card ≤ 4 := by
        dsimp only [S]
        have h1 := Finset.card_insert_le ap ({a,an,bn} : Finset (Fin n))
        have h2 := Finset.card_insert_le a ({an,bn} : Finset (Fin n))
        have h3 := Finset.card_insert_le an ({bn} : Finset (Fin n))
        simp only [Finset.card_singleton] at h3
        omega
      obtain ⟨c,_,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (t:=Finset.univ) (by simp; omega : S.card < (Finset.univ : Finset (Fin n)).card)
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
      have hb : an = b := Fin.ext hab
      have hsucc_inj {a b : Fin n} (h : (a.val+1)%n=(b.val+1)%n) : a=b := by
        apply Fin.ext
        have he (v : Fin n) : (v.val+1)%n=if v.val+1<n then v.val+1 else 0 := by
          split
          · exact Nat.mod_eq_of_lt (by assumption)
          · have hv := v.isLt
            have hz : v.val+1=n := by omega
            simp [hz]
        rw [he,he] at h
        split_ifs at h <;> have := a.isLt <;> have := b.isLt <;> omega
      exact ⟨c,⟨Ne.symm hnot.2.1, fun h => hnot.2.2.1 (Fin.ext h).symm,
                  fun h => hnot.1 (hsucc_inj (h.trans hpred.symm))⟩,
        ⟨fun h => hnot.2.2.1 (h.symm.trans hb.symm), fun h => hnot.2.2.2 (Fin.ext h).symm,
          fun h => hnot.2.1 (hsucc_inj (h.trans hab.symm))⟩⟩
    by_cases hnxt : (a.val+1)%n=b.val
    · obtain ⟨c,hc₁,hc₂⟩ := bridge a b hnxt
      exact (Quot.sound hc₁).trans (Quot.sound hc₂).symm
    · have hnxt' : (b.val+1)%n=a.val := by
        by_contra h'
        exact hab ⟨h,hnxt,h'⟩
      obtain ⟨c,hc₁,hc₂⟩ := bridge b a hnxt'
      exact (Quot.sound hc₂).trans (Quot.sound hc₁).symm
  · obtain ⟨a⟩ := witness
    exact ⟨Quot.mk _ a⟩
