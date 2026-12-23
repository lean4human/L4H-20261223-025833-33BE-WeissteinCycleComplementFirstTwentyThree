import CycleGeometry

open Equiv Function

theorem cycle_arc_card {n : ℕ} (hn : 5 ≤ n) : Nat.card (cycleCoArc n) = n * (n-3) := by
  let offset (i j : Fin n) : ℕ := if i.val ≤ j.val then j.val-i.val else j.val+n-i.val
  have range (i j : Fin n) : offset i j < n := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [offset]
    split <;> omega
  have nextVal (i : Fin n) : (i.val+1)%n = if i.val+1<n then i.val+1 else 0 := by
    have := i.isLt
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show i.val+1=n by omega, Nat.mod_self]
  have good (i j : Fin n) : cycleCoEdge i j ↔ 2 ≤ offset i j ∧ offset i j < n-1 := by
    have hi := i.isLt
    have hj := j.isLt
    unfold cycleCoEdge
    rw [nextVal i,nextVal j]
    change (i ≠ j ∧ (if i.val+1<n then i.val+1 else 0) ≠ j.val ∧
        (if j.val+1<n then j.val+1 else 0) ≠ i.val) ↔ _
    rw [ne_eq, ← Fin.val_inj]
    unfold offset
    split_ifs <;> omega
  let vertex (i : Fin n) (k : Fin (n-3)) : Fin n :=
    ⟨(i.val+k.val+2)%n,Nat.mod_lt _ (by omega)⟩
  have bound (i : Fin n) (k : Fin (n-3)) : i.val+k.val+2 < 2*n := by
    have := i.isLt
    have := k.isLt
    omega
  have vertex_eq (i : Fin n) (k : Fin (n-3)) :
      (vertex i k).val = if i.val+k.val+2 < n then i.val+k.val+2 else i.val+k.val+2-n := by
    change (i.val+k.val+2)%n = _
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by have := bound i k; omega)
  have go (i : Fin n) (k : Fin (n-3)) : offset i (vertex i k) = k.val+2 := by
    unfold offset
    rw [vertex_eq]
    have hi := i.isLt
    have hk := k.isLt
    split_ifs <;> omega
  have back (i j : Fin n) (h : cycleCoEdge i j) :
      vertex i ⟨offset i j-2,by have := (good i j).mp h; omega⟩ = j := by
    apply Fin.ext
    rw [vertex_eq]
    have hi := i.isLt
    have hj := j.isLt
    have h' := (good i j).mp h
    dsimp only
    unfold offset at h' ⊢
    split_ifs at h' ⊢ <;> omega
  let f : (Fin n × Fin (n-3)) ≃ cycleCoArc n :=
    { toFun := fun p => ⟨(p.1,vertex p.1 p.2),(good _ _).2 (by
        rw [go]; have := p.2.isLt; omega)⟩
      invFun := fun d => (d.val.1,⟨offset d.val.1 d.val.2-2,by
        have := (good _ _).mp d.property; omega⟩)
      left_inv := by
        rintro ⟨i,k⟩
        refine Prod.ext rfl (Fin.ext ?_)
        change offset i (vertex i k)-2=k.val
        rw [go]; omega
      right_inv := by
        intro d
        apply Subtype.ext
        exact Prod.ext rfl (back _ _ d.property) }
  rw [← Nat.card_congr f, Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem cycle_no_isolated {n : ℕ} (hn : 5 ≤ n) :
    Nat.card {v : Fin n // ∀ u, ¬ cycleCoEdge v u} = 0 := by
  have h (v : Fin n) : ∃ u, cycleCoEdge v u := by
    let u : Fin n := ⟨(v.val+2)%n,Nat.mod_lt _ (by omega)⟩
    refine ⟨u,?_⟩
    have hv := v.isLt
    have hu := u.isLt
    have hu' : u.val = if v.val+2<n then v.val+2 else v.val+2-n := by
      change (v.val+2)%n = _
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have nextVal (i : Fin n) : (i.val+1)%n = if i.val+1<n then i.val+1 else 0 := by
      have := i.isLt
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [show i.val+1=n by omega, Nat.mod_self]
    unfold cycleCoEdge
    rw [nextVal v,nextVal u,ne_eq, ← Fin.val_inj]
    rw [hu']
    split_ifs <;> omega
  have : IsEmpty {v : Fin n // ∀ u, ¬ cycleCoEdge v u} :=
    ⟨fun w => by obtain ⟨u,hu⟩ := h w.val; exact w.property u hu⟩
  exact Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty _›)

theorem cycle_face_count {n : ℕ} (hn : 5 ≤ n) {s : Fin n → Equiv.Perm (Fin n)}
    (h : cycleCoRotation n s) :
    cycleCoFaces n s = Nat.card (Quotient (Perm.SameCycle.setoid (faceStep s h))) := by
  unfold cycleCoFaces
  rw [cycle_no_isolated hn,add_zero,Nat.card_congr (faceClassEquiv h)]

theorem cycle_face_count_bound {n : ℕ} (hn : 5 ≤ n) {s : Fin n → Equiv.Perm (Fin n)}
    (h : cycleCoRotation n s)
    (hmove : ∀ u v, cycleCoEdge u v → s u v ≠ v) :
    3 * cycleCoFaces n s ≤ n * (n-3) := by
  let f := faceStep s h
  let Q := Quotient (Perm.SameCycle.setoid f)
  have htail (d : cycleCoArc n) : (f d).val.1 = d.val.2 := rfl
  have h1 (d : cycleCoArc n) : f d ≠ d := by
    intro he
    exact d.property.1 ((congrArg (fun z : cycleCoArc n => z.val.1) he).symm.trans (htail d))
  have h2 (d : cycleCoArc n) : f (f d) ≠ d := by
    intro he
    have hsecond := (htail (f d)).symm.trans (congrArg (fun z : cycleCoArc n => z.val.1) he)
    exact hmove d.val.2 d.val.1 d.property.symm hsecond
  classical
  let slot : Q × Fin 3 → cycleCoArc n := fun p => (f ^ p.2.val) p.1.out
  have rep (p : Q × Fin 3) : (Quotient.mk _ (slot p) : Q) = p.1 := by
    refine (Quotient.sound ?_).trans p.1.out_eq
    change f.SameCycle ((f^p.2.val) p.1.out) p.1.out
    rw [Perm.sameCycle_pow_left]
  have hslot : Function.Injective slot := by
    rintro ⟨q,i⟩ ⟨q',j⟩ he
    have hq : q=q' := (rep (q,i)).symm.trans ((congrArg (fun z => (Quotient.mk _ z : Q)) he).trans (rep (q',j)))
    subst q'
    suffices i=j by subst j; rfl
    change (f^i.val) q.out=(f^j.val) q.out at he
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (h1 _ he).elim | exact (h1 _ he.symm).elim |
        exact (h2 _ he).elim | exact (h2 _ he.symm).elim
  have hc := Nat.card_le_card_of_injective slot hslot
  rw [Nat.card_prod,Nat.card_fin,cycle_arc_card hn,mul_comm] at hc
  rwa [cycle_face_count hn h]

theorem cycle_edge_offset {n : ℕ} (hn : 5 ≤ n) (v : Fin n) (k : ℕ) (hk : 2 ≤ k) (hk' : k < n-1) :
    cycleCoEdge v ⟨(v.val+k)%n,Nat.mod_lt _ (by omega)⟩ := by
  let u : Fin n := ⟨(v.val+k)%n,Nat.mod_lt _ (by omega)⟩
  change cycleCoEdge v u
  have hv := v.isLt
  have hu := u.isLt
  have hu' : u.val = if v.val+k<n then v.val+k else v.val+k-n := by
    change (v.val+k)%n = _
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have nextVal (i : Fin n) : (i.val+1)%n = if i.val+1<n then i.val+1 else 0 := by
    have := i.isLt
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show i.val+1=n by omega, Nat.mod_self]
  unfold cycleCoEdge
  rw [nextVal v,nextVal u,ne_eq, ← Fin.val_inj]
  rw [hu']
  split_ifs <;> omega

theorem cycle_rotation_moves {n : ℕ} (hn : 5 ≤ n) {s : Fin n → Perm (Fin n)}
    (h : cycleCoRotation n s) (v u : Fin n) (hu : cycleCoEdge v u) :
    s v u ≠ u := by
  let x : Fin n := ⟨(v.val+2)%n,Nat.mod_lt _ (by omega)⟩
  let y : Fin n := ⟨(v.val+3)%n,Nat.mod_lt _ (by omega)⟩
  have hx : cycleCoEdge v x := cycle_edge_offset hn v 2 (by omega) (by omega)
  have hy : cycleCoEdge v y := cycle_edge_offset hn v 3 (by omega) (by omega)
  have hne : x ≠ y := by
    intro he
    have ht := congrArg Fin.val he
    change (v.val+2)%n=(v.val+3)%n at ht
    have hv := v.isLt
    have modVal (k : ℕ) (hk : k ≤ 3) :
        (v.val+k)%n = if v.val+k<n then v.val+k else v.val+k-n := by
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [modVal 2 (by omega),modVal 3 (by omega)] at ht
    split_ifs at ht <;> omega
  intro he
  exact hne (((h.2 _ _ _ hu hx).eq_of_left he).symm.trans ((h.2 _ _ _ hu hy).eq_of_left he))

theorem cycle_euler_lower {n g : ℕ} (hn : 5 ≤ n) (h : cycleCoRealizes n g) :
    cycleCoEuler n ≤ (g : ℤ) := by
  obtain ⟨s,hs,he⟩ := h
  have hF := cycle_face_count_bound hn hs (cycle_rotation_moves hn hs)
  rw [cycle_arc_card hn,connected_cycleCo hn] at he
  have hcast : (↑(n*(n-3) : ℕ) : ℚ) = (n:ℚ)*((n:ℚ)-3) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 3≤n)]
    norm_num
  have hFaces : 3*(cycleCoFaces n s : ℚ) ≤ (n:ℚ)*((n:ℚ)-3) := by
    rw [← hcast]
    exact_mod_cast hF
  have hEuler : 2*(n:ℚ) - (↑(n*(n-3) : ℕ) : ℚ) + 2*(cycleCoFaces n s : ℚ) =
      4 - 4*(g:ℚ) := by exact_mod_cast he
  rw [hcast] at hEuler
  unfold cycleCoEuler
  rw [Int.ceil_le]
  push_cast
  apply (div_le_iff₀ (by norm_num : (0:ℚ) < 12)).mpr
  nlinarith
