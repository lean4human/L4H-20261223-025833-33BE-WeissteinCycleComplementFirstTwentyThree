import CycleBound

open Equiv Function

instance {n : ℕ} : DecidableRel (@cycleCoEdge n) := fun u v => by
  unfold cycleCoEdge
  infer_instance

noncomputable def tableRotation {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ v, Function.Injective (t v)) : Fin n → Equiv.Perm (Fin n) :=
  fun v => Equiv.ofBijective (t v) ⟨h v, Finite.injective_iff_surjective.mp (h v)⟩

theorem table_rotation_valid {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ v, Function.Injective (t v))
    (hf : ∀ v u, ¬ cycleCoEdge v u → t v u=u)
    (hc : ∀ v u w, cycleCoEdge v u → cycleCoEdge v w →
      ∃ k : Fin n, (t v)^[k.val] u = w) :
    cycleCoRotation n (tableRotation t h) := by
  refine ⟨hf,?_⟩
  intro v u w hu hw
  obtain ⟨k,hk⟩ := hc v u w hu hw
  have he : ((tableRotation t h v)^k.val) u=w := by
    rw [Perm.coe_pow]
    exact hk
  rw [← he]
  exact (Perm.SameCycle.refl _ _).pow_right

theorem checked_quotient_card {α : Type} {R : α → α → Prop} {m : ℕ}
    (code : α → Fin m) (rep : Fin m → α)
    (hi : ∀ a b, R a b → code a = code b)
    (hs : ∀ i, code (rep i)=i)
    (hr : ∀ a, Quot.mk R (rep (code a)) = Quot.mk R a) :
    Nat.card (Quot R) = m := by
  let f := Quot.lift code hi
  let p : Quot R ≃ Fin m :=
    { toFun := f
      invFun := fun i => Quot.mk R (rep i)
      left_inv := fun q => Quot.inductionOn q hr
      right_inv := hs }
  rw [Nat.card_congr p,Nat.card_fin]

theorem faceWalk_card {n m : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : cycleCoRotation n s)
    (code : cycleCoArc n → Fin m) (rep : Fin m → cycleCoArc n)
    (walk : cycleCoArc n → ℕ)
    (hi : ∀ d, code (faceStep s h d)=code d)
    (hs : ∀ i, code (rep i)=i)
    (hr : ∀ d, ((faceStep s h)^ (walk d)) (rep (code d))=d) :
    Nat.card (Quot (fun d e : cycleCoArc n => e.val=(d.val.2,s d.val.2 d.val.1)))=m := by
  apply checked_quotient_card code rep
  · intro a b hab
    have he : b=faceStep s h a := Subtype.ext hab
    rw [he,hi]
  · exact hs
  · intro d
    apply (sameFace_iff h _ _).2
    have hh := (Perm.SameCycle.refl (faceStep s h) (rep (code d))).pow_right (n := walk d)
    rw [hr d] at hh
    exact hh

theorem cycleCoEdge3_none (u v : Fin 3) : ¬ cycleCoEdge u v := by
  revert u v
  decide

theorem cycleCoComponents3 : Nat.card (Quot (@cycleCoEdge 3))=3 := by
  apply checked_quotient_card (fun (i : Fin 3) => i) (fun i => i)
  · intro a b h; exact False.elim (cycleCoEdge3_none a b h)
  · intro i; rfl
  · intro a; rfl

theorem cycleCoComponents4 : Nat.card (Quot (@cycleCoEdge 4))=2 := by
  let code : Fin 4 → Fin 2 := fun i => ⟨i.val%2,by omega⟩
  let rep : Fin 2 → Fin 4 := fun i => ⟨i.val,by have := i.isLt; omega⟩
  apply checked_quotient_card code rep
  · decide
  · decide
  · intro a
    by_cases h : rep (code a)=a
    · rw [h]
    · apply Quot.sound
      have h' : ∀ a : Fin 4, rep (code a)≠a → cycleCoEdge (rep (code a)) a := by decide
      exact h' a h

theorem isolated_count3 : Nat.card {v : Fin 3 // ∀ u, ¬ cycleCoEdge v u}=3 := by
  let e : {v : Fin 3 // ∀ u, ¬ cycleCoEdge v u} ≃ Fin 3 :=
    {toFun := Subtype.val, invFun := fun v => ⟨v,cycleCoEdge3_none v⟩,
      left_inv := fun _ => by rfl, right_inv := fun _ => rfl}
  rw [Nat.card_congr e,Nat.card_fin]

theorem isolated_count4 : Nat.card {v : Fin 4 // ∀ u, ¬ cycleCoEdge v u}=0 := by
  have he : ∀ v : Fin 4, ∃ u, cycleCoEdge v u := by decide
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun v => by
    obtain ⟨u,hu⟩ := he v.val
    exact v.property u hu⟩)

theorem cycleCoRealizes3 : cycleCoRealizes 3 0 := by
  let s : Fin 3 → Perm (Fin 3) := fun _ => 1
  have h : cycleCoRotation 3 s := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro v u w hu _
    exact False.elim (cycleCoEdge3_none v u hu)
  refine ⟨s,h,?_⟩
  have ha : Nat.card (cycleCoArc 3) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun d => cycleCoEdge3_none _ _ d.property⟩)
  have hq : Nat.card (Quot (fun d e : cycleCoArc 3 => e.val=(d.val.2,s d.val.2 d.val.1))) = 0 := by
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun q => cycleCoEdge3_none _ _ q.out.property⟩)
  unfold cycleCoFaces
  rw [ha,hq,isolated_count3,cycleCoComponents3]
  norm_num
