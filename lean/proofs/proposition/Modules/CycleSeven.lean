import SmallRotations

open Equiv Function

def Tri7 := {S : Finset (Fin 7) // S.card=3 ∧ ∀ a ∈ S, ∀ b ∈ S, a≠b → cycleCoEdge a b}

theorem tri7_count : Nat.card Tri7 = 7 := by
  classical
  let p (S : Finset (Fin 7)) := S.card=3 ∧ ∀ a ∈ S, ∀ b ∈ S, a≠b → cycleCoEdge a b
  let : DecidablePred p := by
    intro S
    dsimp only [p]
    infer_instance
  change Nat.card {S // p S} = 7
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem no_two_step_return {s : Fin 7 → Perm (Fin 7)} (hs : cycleCoRotation 7 s)
    {v u : Fin 7} (he : cycleCoEdge v u) : s v (s v u) ≠ u := by
  intro h
  have hcard : ∃ w : Fin 7, cycleCoEdge v w ∧ w ≠ u ∧ w ≠ s v u := by
    exact (show ∀ v u x : Fin 7, ∃ w, cycleCoEdge v w ∧ w≠u ∧ w≠x by decide) _ _ _
  obtain ⟨w,hw,hu,hv⟩ := hcard
  obtain ⟨k,hk⟩ := (hs.2 _ _ _ he hw).exists_nat_pow_eq
  have hper : IsPeriodicPt (s v : Fin 7 → Fin 7) 2 u := h
  rw [Perm.coe_pow, ← hper.iterate_mod_apply] at hk
  have hcases : k % 2=0 ∨ k % 2=1 := by omega
  rcases hcases with hzero|hone
  · rw [hzero,iterate_zero_apply] at hk
    exact hu hk.symm
  · rw [hone] at hk
    change s v u = w at hk
    exact hv hk.symm

theorem small_finset_card (a b c : Fin 7) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ({a,b,c} : Finset (Fin 7)).card=3 := by simp [ab,ac,bc]

theorem cycle_seven_face_bound {s : Fin 7 → Perm (Fin 7)} (hs : cycleCoRotation 7 s) :
    cycleCoFaces 7 s ≤ 8 := by
  classical
  let f := faceStep s hs
  let Q := Quotient (Perm.SameCycle.setoid f)
  have tail (d : cycleCoArc 7) : (f d).val.1=d.val.2 := rfl
  have h1 (d : cycleCoArc 7) : f d ≠ d := by
    intro h
    exact d.property.1 ((congrArg (fun e : cycleCoArc 7 => e.val.1) h).symm.trans (tail d))
  have h2 (d : cycleCoArc 7) : f (f d) ≠ d := by
    intro he
    have hz := (tail (f d)).symm.trans (congrArg (fun e : cycleCoArc 7 => e.val.1) he)
    exact cycle_rotation_moves (by decide) hs _ _ d.property.symm hz
  let t (q : Q) := f (f (f q.out)) = q.out
  let tri (q : Q) (h : t q) : Tri7 := by
    let a := q.out.val.1
    let b := q.out.val.2
    let c := (f q.out).val.2
    have hfa : (f (f q.out)).val.2=a :=
      (tail (f (f q.out))).symm.trans (congrArg (fun e : cycleCoArc 7 => e.val.1) h)
    have hab : cycleCoEdge a b := q.out.property
    have hbc : cycleCoEdge b c := by
      have hp := (f q.out).property
      rwa [tail q.out] at hp
    have hca : cycleCoEdge c a := by
      have he := (f (f q.out)).property
      rwa [tail (f q.out),hfa] at he
    refine ⟨{a,b,c},small_finset_card a b c hab.1 hca.1.symm hbc.1,?_⟩
    intro u hu v hv hne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
    all_goals first | exact (hne rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
  have tri_inj (q r : Q) (hq : t q) (hr : t r) (he : tri q hq = tri r hr) : q=r := by
    let a := q.out.val.1
    let b := q.out.val.2
    let c := (f q.out).val.2
    let d := r.out.val.1
    let e := r.out.val.2
    let g := (f r.out).val.2
    have qc : (f (f q.out)).val.2=a :=
      (tail (f (f q.out))).symm.trans (congrArg (fun e : cycleCoArc 7 => e.val.1) hq)
    have rc : (f (f r.out)).val.2=d :=
      (tail (f (f r.out))).symm.trans (congrArg (fun e : cycleCoArc 7 => e.val.1) hr)
    have hset : ({a,b,c} : Finset (Fin 7)) = {d,e,g} := congrArg Subtype.val he
    have hab : a ≠ b := q.out.property.1
    have hbc : b ≠ c := by
      have hh := (f q.out).property.1
      rwa [tail q.out] at hh
    have hca : c ≠ a := by
      have hh := (f (f q.out)).property.1
      rwa [tail (f q.out),qc] at hh
    have hde : d ≠ e := r.out.property.1
    have heg : e ≠ g := by
      have hh := (f r.out).property.1
      rwa [tail r.out] at hh
    have hgd : g ≠ d := by
      have hh := (f (f r.out)).property.1
      rwa [tail (f r.out),rc] at hh
    have label_of_step (x : cycleCoArc 7) : (Quotient.mk _ (f x) : Q) = Quotient.mk _ x :=
      Quotient.sound ((Perm.SameCycle.refl f x).apply_right.symm)
    have rq : (Quotient.mk _ r.out : Q)=r := r.out_eq
    have qq : (Quotient.mk _ q.out : Q)=q := q.out_eq
    have same (x y : cycleCoArc 7) (hh : x.val=y.val) :
        (Quotient.mk _ x : Q) = Quotient.mk _ y := congrArg (Quotient.mk _) (Subtype.ext hh)
    have qSteps : (f q.out).val = (b,c) ∧ (f (f q.out)).val=(c,a) :=
      ⟨Prod.ext (tail q.out) rfl,Prod.ext (tail (f q.out)) qc⟩
    have step_at_a : s a c=b := by
      have h := congrArg (fun z : cycleCoArc 7 => z.val.2) hq
      change s (f (f q.out)).val.2 (f (f q.out)).val.1 = b at h
      rw [qc,tail (f q.out)] at h
      exact h
    have step_at_b : s b a=c := rfl
    have step_at_c : s c b=a := qc
    have rSteps : (f r.out).val = (e,g) ∧ (f (f r.out)).val=(g,d) :=
      ⟨Prod.ext (tail r.out) rfl,Prod.ext (tail (f r.out)) rc⟩
    have rd : d=a ∨ d=b ∨ d=c := by
      have hh : d ∈ ({a,b,c} : Finset (Fin 7)) := by rw [hset]; simp
      simpa using hh
    have re : e=a ∨ e=b ∨ e=c := by
      have hh : e ∈ ({a,b,c} : Finset (Fin 7)) := by rw [hset]; simp
      simpa using hh
    have rg : g=a ∨ g=b ∨ g=c := by
      have hh : g ∈ ({a,b,c} : Finset (Fin 7)) := by rw [hset]; simp
      simpa using hh
    have case1 (hD : d=a) (hE : e=b) : q=r :=
      qq.symm.trans ((same q.out r.out (Prod.ext hD.symm hE.symm)).trans rq)
    have case2 (hD : d=b) (hE : e=c) : q=r :=
      qq.symm.trans ((label_of_step q.out).symm.trans
        ((same (f q.out) r.out (qSteps.1.trans (Prod.ext hD.symm hE.symm))).trans rq))
    have case3 (hD : d=c) (hE : e=a) : q=r :=
      qq.symm.trans ((label_of_step q.out).symm.trans ((label_of_step (f q.out)).symm.trans
        ((same (f (f q.out)) r.out (qSteps.2.trans (Prod.ext hD.symm hE.symm))).trans rq)))
    have back1 (hD : d=b) (hE : e=a) (hG : g=c) : False := by
      have h1' : s a b=c := by simpa only [hD,hE,hG] using (show s e d=g from rfl)
      exact no_two_step_return hs (show cycleCoEdge a b from q.out.property) (h1' ▸ step_at_a)
    have back2 (hD : d=c) (hE : e=b) (hG : g=a) : False := by
      have h1' : s b c=a := by simpa only [hD,hE,hG] using (show s e d=g from rfl)
      exact no_two_step_return hs (show cycleCoEdge b a from q.out.property.symm) (step_at_b ▸ h1')
    have back3 (hD : d=a) (hE : e=c) (hG : g=b) : False := by
      have h1' : s c a=b := by simpa only [hD,hE,hG] using (show s e d=g from rfl)
      have hab' : cycleCoEdge c b := by
        have hx := (f q.out).property.symm
        rwa [tail q.out] at hx
      exact no_two_step_return hs hab' (step_at_c ▸ h1')
    rcases rd with hd|hd|hd
    · rcases re with he|he|he
      · exact (hde (hd.trans he.symm)).elim
      · exact case1 hd he
      · rcases rg with hg|hg|hg
        · exact (hgd (hg.trans hd.symm)).elim
        · exact (back3 hd he hg).elim
        · exact (heg (he.trans hg.symm)).elim
    · rcases re with he|he|he
      · rcases rg with hg|hg|hg
        · exact (heg (he.trans hg.symm)).elim
        · exact (hgd (hg.trans hd.symm)).elim
        · exact (back1 hd he hg).elim
      · exact (hde (hd.trans he.symm)).elim
      · exact case2 hd he
    · rcases re with he|he|he
      · exact case3 hd he
      · rcases rg with hg|hg|hg
        · exact (back2 hd he hg).elim
        · exact (heg (he.trans hg.symm)).elim
        · exact (hgd (hg.trans hd.symm)).elim
      · exact (hde (hd.trans he.symm)).elim
  let S := {q : Q // t q}
  let L := {q : Q // ¬ t q}
  let : Finite Tri7 := Finite.of_injective Subtype.val Subtype.val_injective
  have hS : Nat.card S ≤ 7 := by
    rw [← tri7_count]
    exact Nat.card_le_card_of_injective (fun (q : S) => tri q.val q.property)
      (fun q r he => Subtype.ext (tri_inj _ _ q.property r.property he))
  let index : (S × Fin 3) ⊕ (L × Fin 4) → Q × Fin 4
    | .inl (q,i) => (q.val,⟨i.val,by omega⟩)
    | .inr (q,i) => (q.val,i)
  have hi : Function.Injective index := by
    rintro (⟨q,i⟩|⟨q,i⟩) (⟨r,j⟩|⟨r,j⟩) h
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg (fun x : Q × Fin 4 => x.2.val) h)))
    · have he : q.val=r.val := congrArg Prod.fst h
      exact False.elim (r.property (he ▸ q.property))
    · have he : q.val=r.val := congrArg Prod.fst h
      exact False.elim (q.property (he.symm ▸ r.property))
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Q × Fin 4 => z.2) h))
  let slot (p : Q × Fin 4) : cycleCoArc 7 := (f^p.2.val) p.1.out
  have hslot : Function.Injective (slot ∘ index) := by
    intro x y hxy
    apply hi
    let p := index x
    let q := index y
    change slot p=slot q at hxy
    have rep (v : Q × Fin 4) : (Quotient.mk _ (slot v) : Q) = v.1 := by
      refine (Quotient.sound ?_).trans v.1.out_eq
      change f.SameCycle ((f^v.2.val) v.1.out) v.1.out
      rw [Perm.sameCycle_pow_left]
    have hpq : p.1=q.1 := (rep p).symm.trans ((congrArg (fun z => (Quotient.mk _ z : Q)) hxy).trans (rep q))
    have noreturn (v : Q × Fin 4) (hv : v=index x ∨ v=index y) : v.2.val=3 → ¬ t v.1 := by
      rcases hv with rfl|rfl
      · cases x with
        | inl x => intro h; have := x.2.isLt; change x.2.val=3 at h; omega
        | inr x => exact fun _ => x.1.property
      · cases y with
        | inl y => intro h; have := y.2.isLt; change y.2.val=3 at h; omega
        | inr y => exact fun _ => y.1.property
    have hp : p.2.val=3 → ¬t p.1 := noreturn p (Or.inl rfl)
    have hq : q.2.val=3 → ¬t p.1 := fun he hp' => noreturn q (Or.inr rfl) he (hpq ▸ hp')
    refine Prod.ext hpq (Fin.ext ?_)
    revert hxy hp hq
    generalize hp₂ : p.2 = i
    generalize hq₂ : q.2 = j
    intro he hpi hqi
    have hh : (f^i.val) p.1.out = (f^j.val) p.1.out := by
      change (f^p.2.val) p.1.out = (f^q.2.val) q.1.out at he
      rwa [hp₂,hq₂,← hpq] at he
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (h1 _ hh).elim | exact (h1 _ hh.symm).elim | exact (h2 _ hh).elim | exact (h2 _ hh.symm).elim | exact (hpi rfl hh).elim | exact (hqi rfl hh.symm).elim
  have hd := Nat.card_le_card_of_injective (slot ∘ index) hslot
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,cycle_arc_card (by decide)] at hd
  let untag : S ⊕ L ≃ Q :=
    { toFun := fun v => v.elim Subtype.val Subtype.val
      invFun := fun q => if h : t q then Sum.inl ⟨q,h⟩ else Sum.inr ⟨q,h⟩
      left_inv := by rintro (q|q) <;> simp [q.property]
      right_inv := by intro q; by_cases h : t q <;> simp [h] }
  have hcard := Nat.card_congr untag
  rw [Nat.card_sum] at hcard
  rw [cycle_face_count (by decide) hs]
  change Nat.card Q ≤ 8
  omega

theorem cycleCoMinimum7 : cycleCoMinimum 7 1 := by
  refine ⟨cycleCoRealizes7,?_⟩
  intro g hg
  obtain ⟨s,hs,he⟩ := hg
  have hb := cycle_seven_face_bound hs
  rw [cycle_arc_card (by decide),connected_cycleCo (by decide)] at he
  omega
