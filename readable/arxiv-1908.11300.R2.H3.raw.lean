import OMAReductions.R_arxiv_1908_11300_R2
import Mathlib

namespace HertzPicouleau

open Classical
open OMA.S_arxiv_1908_11300

/-!
## Stage 1: Core Infrastructure, Necessity, Bitmask Kernel Verifier Soundness,
## State U(k) & Dual State U'(k), Reverse-Mirror Duality, Theorem U,
## HP Lemmas 2 & 3, and m = 2 O/E Formula
-/

lemma card_vert_eq_sum (ks : List ℕ) :
    Fintype.card (Vert ks) = ks.sum := by
  simp [Vert, Fintype.card_sigma, Fin.sum_univ_def]

/-- Equivalent GDL predicate using `Fin ks.sum` directly. -/
def HasCycleGDL (ks : List ℕ) : Prop :=
  ∃ f : Vert ks ≃ Fin ks.sum,
    Function.Injective fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)

lemma hasCycleGDL_iff_hasGDL (ks : List ℕ) : HasCycleGDL ks ↔ HasGDL ks := by
  have hc : Fintype.card (Vert ks) = ks.sum := card_vert_eq_sum ks
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (finCongr hc.symm), ?_⟩
    intro v₁ v₂ h
    apply hf
    simpa [finCongr] using h
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (finCongr hc), ?_⟩
    intro v₁ v₂ h
    apply hf
    simpa [finCongr] using h

/-- Vertex equivalence induced by a list permutation, commuting with `next`. -/
lemma vertEquivOfPerm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Vert ks₁ ≃ Vert ks₂, ∀ v, e (next v) = next (e v) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let toF : Vert (x :: l₁) → Vert (x :: l₂) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: l₁)[i] → Vert (x :: l₂))
        (fun j => ⟨⟨0, by simp⟩, j⟩)
        (fun i' j => let p := e ⟨i', j⟩; ⟨p.1.succ, p.2⟩) i j
    let invF : Vert (x :: l₂) → Vert (x :: l₁) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: l₂)[i] → Vert (x :: l₁))
        (fun j => ⟨⟨0, by simp⟩, j⟩)
        (fun i' j => let p := e.symm ⟨i', j⟩; ⟨p.1.succ, p.2⟩) i j
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, invF (toF ⟨i, j⟩) = ⟨i, j⟩) ?_ ?_ i j
        · intro j; rfl
        · intro i' j
          simp only [toF, invF, Fin.cases_succ]
          have h1 : (⟨(e ⟨i', j⟩).1, (e ⟨i', j⟩).2⟩ : Vert l₂) = e ⟨i', j⟩ := rfl
          rw [h1, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, toF (invF ⟨i, j⟩) = ⟨i, j⟩) ?_ ?_ i j
        · intro j; rfl
        · intro i' j
          simp only [toF, invF, Fin.cases_succ]
          have h1 : (⟨(e.symm ⟨i', j⟩).1, (e.symm ⟨i', j⟩).2⟩ : Vert l₁) = e.symm ⟨i', j⟩ := rfl
          rw [h1, Equiv.apply_symm_apply]
    }, ?_⟩
    rintro ⟨i, j⟩
    refine Fin.cases (motive := fun i => ∀ j, toF (next ⟨i, j⟩) = next (toF ⟨i, j⟩)) ?_ ?_ i j
    · intro j; rfl
    · intro i' j
      have h1 := he ⟨i', j⟩
      simp only [toF, next, Fin.cases_succ] at h1 ⊢
      exact congrArg (fun p : Vert l₂ => (⟨p.1.succ, p.2⟩ : Vert (x :: l₂))) h1
  | @swap x y l =>
    let toF : Vert (y :: x :: l) → Vert (x :: y :: l) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (y :: x :: l)[i] → Vert (x :: y :: l))
        (fun j => ⟨⟨1, by simp⟩, j⟩)
        (fun i₁ => Fin.cases (motive := fun i₁ => Fin (y :: x :: l)[i₁.succ] → Vert (x :: y :: l))
          (fun j => ⟨⟨0, by simp⟩, j⟩)
          (fun i₂ j => ⟨i₂.succ.succ, j⟩) i₁) i j
    let invF : Vert (x :: y :: l) → Vert (y :: x :: l) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: y :: l)[i] → Vert (y :: x :: l))
        (fun j => ⟨⟨1, by simp⟩, j⟩)
        (fun i₁ => Fin.cases (motive := fun i₁ => Fin (x :: y :: l)[i₁.succ] → Vert (y :: x :: l))
          (fun j => ⟨⟨0, by simp⟩, j⟩)
          (fun i₂ j => ⟨i₂.succ.succ, j⟩) i₁) i j
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, invF (toF ⟨i, j⟩) = ⟨i, j⟩)
          (fun _ => rfl)
          (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, invF (toF ⟨i₁.succ, j⟩) = ⟨i₁.succ, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i₁) i j
      right_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, toF (invF ⟨i, j⟩) = ⟨i, j⟩)
          (fun _ => rfl)
          (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, toF (invF ⟨i₁.succ, j⟩) = ⟨i₁.succ, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i₁) i j
    }, ?_⟩
    rintro ⟨i, j⟩
    refine Fin.cases (motive := fun i => ∀ j, toF (next ⟨i, j⟩) = next (toF ⟨i, j⟩))
      (fun _ => rfl)
      (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, toF (next ⟨i₁.succ, j⟩) = next (toF ⟨i₁.succ, j⟩))
        (fun _ => rfl) (fun _ _ => rfl) i₁) i j
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun v => by simp [he₁, he₂]⟩

lemma hasCycleGDL_of_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    HasCycleGDL ks₁ → HasCycleGDL ks₂ := by
  rintro ⟨f, hf⟩
  rcases vertEquivOfPerm hp with ⟨e, he⟩
  have hs : ks₁.sum = ks₂.sum := hp.sum_eq
  refine ⟨e.symm.trans (f.trans (finCongr hs)), ?_⟩
  intro v₁ v₂ h
  have h1 : ∀ v, e.symm (next v) = next (e.symm v) := by
    intro v; apply e.injective; simp [he]
  have hf_eq : ((f (next (e.symm v₁)) : ℕ) : ℤ) - (f (e.symm v₁) : ℕ) =
               ((f (next (e.symm v₂)) : ℕ) : ℤ) - (f (e.symm v₂) : ℕ) := by
    simpa [h1, finCongr] using h
  exact e.symm.injective (hf hf_eq)

/-! ### Necessity: C_3 and C_2 + C_3 have no GDL -/


def HasStateU (ks_free ks_act : List ℕ) : Prop :=
  ∃ (h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i])
    (f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum),
    Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
    ∀ i : Fin ks_act.length,
      let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
      have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
        simpa [idx, List.getElem_append_right] using h2 i
      (f ⟨idx, ⟨0, by omega⟩⟩ : ℕ) = i.1 ∧
      (f ⟨idx, ⟨1, by omega⟩⟩ : ℕ) = (ks_free ++ ks_act).sum - 2 - i.1


lemma finRotate_val_eq (n : ℕ) (x : Fin n) :
    (finRotate n x : ℕ) = if x.1 + 1 < n then x.1 + 1 else 0 := by
  rcases n with _ | m
  · exact Fin.elim0 x
  · by_cases h : x.1 + 1 < m + 1
    · rw [if_pos h]
      simp only [finRotate_apply, Fin.val_add, Fin.val_one']
      rcases m with _ | m'
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m' + 2), Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have heq : x = Fin.last m := by ext; simp [Fin.last]; omega
      subst heq
      simp [finRotate_apply]

def checkCycleArcs (M first cur : ℕ) (rest : List ℕ) (vm dm : ℕ) : Option (ℕ × ℕ) :=
  if cur ≥ M || vm.testBit cur then none
  else
    let vm' := vm ||| (1 <<< cur)
    match rest with
    | [] =>
      let di := first + M - cur
      if dm.testBit di then none else some (vm', dm ||| (1 <<< di))
    | nxt :: tl =>
      let di := nxt + M - cur
      if dm.testBit di then none
      else checkCycleArcs M first nxt tl vm' (dm ||| (1 <<< di))

def checkAllCycles (M : ℕ) (cs : List (List ℕ)) (vm dm : ℕ) : Bool :=
  match cs with
  | [] => true
  | [] :: _ => false
  | (h :: t) :: rest =>
    match checkCycleArcs M h h t vm dm with
    | none => false
    | some (vm', dm') => checkAllCycles M rest vm' dm'

def verifyTableBool (M : ℕ) (cs : List (List ℕ)) : Bool :=
  (cs.map List.length).sum == M && checkAllCycles M cs 0 0

def checkStateUBool (M k : ℕ) (cs : List (List ℕ)) : Bool :=
  let act := cs.drop (cs.length - k)
  k ≤ cs.length &&
  (List.range k).all fun i =>
    match act[i]? with
    | some (a :: b :: _) => a == i && b == M - 2 - i
    | _ => false

def verifyTableUBool (M k : ℕ) (cs : List (List ℕ)) : Bool :=
  verifyTableBool M cs && checkStateUBool M k cs

lemma testBit_or_shiftLeft (m a b : ℕ) :
    (m ||| (1 <<< a)).testBit b = (m.testBit b || decide (a = b)) := by
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hlt : a ≤ b
    · have hne : b - a ≠ 0 := by omega
      have htb : Nat.testBit 1 (b - a) = false := by
        cases h1 : Nat.testBit 1 (b - a)
        · rfl
        · exfalso; exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1)
      simp [h, hlt, htb]
    · simp [h, hlt]

def cycleArcPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | h :: t => go h h t
where
  go (first cur : ℕ) : List ℕ → List (ℕ × ℕ)
    | [] => [(cur, first)]
    | nxt :: tl => (cur, nxt) :: go first nxt tl

lemma checkCycleArcs_sound (M first cur : ℕ) (rest : List ℕ) (vm dm vm' dm' : ℕ)
    (hok : checkCycleArcs M first cur rest vm dm = some (vm', dm')) :
    (∀ b, vm.testBit b = true → vm'.testBit b = true) ∧
    (∀ b, dm.testBit b = true → dm'.testBit b = true) ∧
    (∀ p ∈ cycleArcPairs.go first cur rest,
      p.1 < M ∧ vm.testBit p.1 = false ∧ vm'.testBit p.1 = true ∧
      dm.testBit (p.2 + M - p.1) = false ∧ dm'.testBit (p.2 + M - p.1) = true) ∧
    ((cycleArcPairs.go first cur rest).map Prod.fst).Nodup ∧
    ((cycleArcPairs.go first cur rest).map (fun p => p.2 + M - p.1)).Nodup := by
  induction rest generalizing cur vm dm with
  | nil =>
    unfold checkCycleArcs at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    split_ifs at hok with h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    push Not at h1
    have hlt : cur < M := by omega
    have hvm : vm.testBit cur = false := by cases h : vm.testBit cur <;> simp_all
    have hdm : dm.testBit (first + M - cur) = false := by
      cases h : dm.testBit (first + M - cur) <;> simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb; rw [testBit_or_shiftLeft, hb]; rfl
    · intro b hb; rw [testBit_or_shiftLeft, hb]; rfl
    · intro p hp
      simp only [cycleArcPairs.go, List.mem_singleton] at hp
      subst hp
      refine ⟨hlt, hvm, ?_, hdm, ?_⟩
      · rw [testBit_or_shiftLeft]; simp
      · rw [testBit_or_shiftLeft]; simp
    · simp [cycleArcPairs.go]
    · simp [cycleArcPairs.go]
  | cons nxt tl ih =>
    unfold checkCycleArcs at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    split_ifs at hok with h1 h2
    push Not at h1
    have hlt : cur < M := by omega
    have hvm : vm.testBit cur = false := by cases h : vm.testBit cur <;> simp_all
    have hdm : dm.testBit (nxt + M - cur) = false := by
      cases h : dm.testBit (nxt + M - cur) <;> simp_all
    rcases ih nxt (vm ||| (1 <<< cur)) (dm ||| (1 <<< (nxt + M - cur))) hok with
      ⟨hvm_mono, hdm_mono, hmem, hnd_v, hnd_d⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb; apply hvm_mono; rw [testBit_or_shiftLeft, hb]; rfl
    · intro b hb; apply hdm_mono; rw [testBit_or_shiftLeft, hb]; rfl
    · intro p hp
      simp only [cycleArcPairs.go, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨hlt, hvm, hvm_mono _ (by rw [testBit_or_shiftLeft]; simp),
                hdm, hdm_mono _ (by rw [testBit_or_shiftLeft]; simp)⟩
      · rcases hmem p hp with ⟨hp1, hpv0, hpv1, hpd0, hpd1⟩
        refine ⟨hp1, ?_, hpv1, ?_, hpd1⟩
        · rw [testBit_or_shiftLeft] at hpv0; simpa using (Bool.or_eq_false_iff.mp hpv0).1
        · rw [testBit_or_shiftLeft] at hpd0; simpa using (Bool.or_eq_false_iff.mp hpd0).1
    · simp only [cycleArcPairs.go, List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_v⟩
      intro hmem_cur
      rw [List.mem_map] at hmem_cur
      rcases hmem_cur with ⟨p, hp, rfl⟩
      have := (hmem p hp).2.1
      rw [testBit_or_shiftLeft] at this
      simp at this
    · simp only [cycleArcPairs.go, List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_d⟩
      intro hmem_d
      rw [List.mem_map] at hmem_d
      rcases hmem_d with ⟨p, hp, hpeq⟩
      have := (hmem p hp).2.2.2.1
      rw [hpeq, testBit_or_shiftLeft] at this
      simp at this

lemma checkAllCycles_sound (M : ℕ) (cs : List (List ℕ)) (vm dm : ℕ)
    (hok : checkAllCycles M cs vm dm = true) :
    (∀ c ∈ cs, c ≠ []) ∧
    (∀ p ∈ cs.flatMap cycleArcPairs, p.1 < M ∧ vm.testBit p.1 = false ∧ dm.testBit (p.2 + M - p.1) = false) ∧
    ((cs.flatMap cycleArcPairs).map Prod.fst).Nodup ∧
    ((cs.flatMap cycleArcPairs).map (fun p => p.2 + M - p.1)).Nodup := by
  induction cs generalizing vm dm with
  | nil => simp
  | cons c rest ih =>
    cases c with
    | nil => simp [checkAllCycles] at hok
    | cons h t =>
      simp only [checkAllCycles] at hok
      cases hca : checkCycleArcs M h h t vm dm with
      | none => simp [hca] at hok
      | some vd =>
        rcases vd with ⟨vm', dm'⟩
        simp only [hca] at hok
        rcases checkCycleArcs_sound M h h t vm dm vm' dm' hca with
          ⟨hvm_m, hdm_m, hmem1, hndv1, hndd1⟩
        rcases ih vm' dm' hok with ⟨hne2, hmem2, hndv2, hndd2⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.cons_ne_nil _ _
          · exact hne2 x hx
        · intro p hp
          simp only [List.flatMap_cons, List.mem_append, cycleArcPairs] at hp
          rcases hp with hp | hp
          · rcases hmem1 p hp with ⟨h1, h2, _, h4, _⟩
            exact ⟨h1, h2, h4⟩
          · rcases hmem2 p hp with ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, ?_⟩
            · cases hv : vm.testBit p.1
              · rfl
              · exact absurd (hvm_m _ hv) (by simp [h2])
            · cases hd : dm.testBit (p.2 + M - p.1)
              · rfl
              · exact absurd (hdm_m _ hd) (by simp [h3])
        · simp only [List.flatMap_cons, List.map_append, List.nodup_append, cycleArcPairs]
          refine ⟨hndv1, hndv2, ?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1 hy2
          rcases hx1 with ⟨p1, hp1, rfl⟩
          rcases hy2 with ⟨p2, hp2, hp12⟩
          have h1 := (hmem1 p1 hp1).2.2.1
          have h2 := (hmem2 p2 hp2).2.1
          rw [hp12] at h2
          simp [h1] at h2
        · simp only [List.flatMap_cons, List.map_append, List.nodup_append, cycleArcPairs]
          refine ⟨hndd1, hndd2, ?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1 hy2
          rcases hx1 with ⟨p1, hp1, rfl⟩
          rcases hy2 with ⟨p2, hp2, hp12⟩
          have h1 := (hmem1 p1 hp1).2.2.2.2
          have h2 := (hmem2 p2 hp2).2.2
          rw [hp12] at h2
          simp [h1] at h2

lemma cycleArcPairs_go_length (first cur : ℕ) (rest : List ℕ) :
    (cycleArcPairs.go first cur rest).length = rest.length + 1 := by
  induction rest generalizing cur with
  | nil => rfl
  | cons nxt tl ih => simp [cycleArcPairs.go, ih]

lemma cycleArcPairs_length (c : List ℕ) :
    (cycleArcPairs c).length = c.length := by
  cases c with
  | nil => rfl
  | cons h t => simp [cycleArcPairs, cycleArcPairs_go_length]

lemma cycleArcPairs_go_getElem (first cur : ℕ) (rest : List ℕ) (j : ℕ) (hj : j < rest.length + 1) :
    (cycleArcPairs.go first cur rest)[j]'(by rw [cycleArcPairs_go_length]; exact hj) =
    ((cur :: rest)[j]'(by simpa using hj),
     if hlt : j + 1 < rest.length + 1 then (cur :: rest)[j + 1]'(by simpa using hlt) else first) := by
  induction rest generalizing cur j with
  | nil =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [cycleArcPairs.go]
  | cons nxt tl ih =>
    cases j with
    | zero => simp [cycleArcPairs.go]
    | succ j' =>
      have hj' : j' < tl.length + 1 := by simp at hj; omega
      simp only [cycleArcPairs.go, List.getElem_cons_succ]
      rw [ih nxt j' hj']
      by_cases hlt : j' + 1 < tl.length + 1
      · have hlt2 : j' + 1 + 1 < (nxt :: tl).length + 1 := by simp; omega
        rw [dif_pos hlt, dif_pos hlt2]
        rfl
      · have hlt2 : ¬ (j' + 1 + 1 < (nxt :: tl).length + 1) := by simp; omega
        rw [dif_neg hlt, dif_neg hlt2]

lemma cycleArcPairs_getElem (cyc : List ℕ) (j : ℕ) (hj : j < cyc.length) :
    (cycleArcPairs cyc)[j]'(by rw [cycleArcPairs_length]; exact hj) =
    (cyc[j], cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))) := by
  cases cyc with
  | nil => simp at hj
  | cons h t =>
    simp only [cycleArcPairs]
    rw [cycleArcPairs_go_getElem h h t j (by simpa using hj)]
    congr 1
    by_cases hlt : j + 1 < t.length + 1
    · have hmod : (j + 1) % (t.length + 1) = j + 1 := Nat.mod_eq_of_lt hlt
      simp [hlt, hmod]
    · have heq : j + 1 = t.length + 1 := by simp at hj ⊢; omega
      have hmod : (j + 1) % (t.length + 1) = 0 := by rw [heq, Nat.mod_self]
      simp [hlt, hmod]

/-- Bridge from `verifyTableBool M cs = true` to an explicit `HasCycleGDL (cs.map List.length)`
    whose labeling `f` literally evaluates to `cs[i][j]`! -/
lemma gdl_of_verifyTableBool (M : ℕ) (cs : List (List ℕ))
    (hok : verifyTableBool M cs = true) :
    ∃ (_hsum : (cs.map List.length).sum = M)
      (f : Vert (cs.map List.length) ≃ Fin (cs.map List.length).sum),
      Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
      ∀ v : Vert (cs.map List.length),
        (f v : ℕ) = (cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2) := by
  unfold verifyTableBool at hok
  rw [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hsum, hall⟩
  rcases checkAllCycles_sound M cs 0 0 hall with ⟨hne, hmem, hndv, hndd⟩
  let pairs := cs.flatMap cycleArcPairs
  have hplen : pairs.length = (cs.map List.length).sum := by
    simp [pairs, List.length_flatMap, cycleArcPairs_length]
  have hflat_get : ∀ (i : ℕ) (hi : i < cs.length) (j : ℕ) (hj : j < cs[i].length),
      ∃ (pidx : ℕ) (hpidx : pidx < pairs.length),
        pidx = ((cs.take i).map List.length).sum + j ∧
        pairs[pidx]'hpidx = (cs[i][j], cs[i][(j + 1) % cs[i].length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi j hj
    have hsplit : cs = cs.take i ++ cs[i] :: cs.drop (i + 1) := by
      have h1 : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hi
      rw [← h1, List.take_append_drop]
    have hlt_p : ((cs.take i).map List.length).sum + j < pairs.length := by
      rw [hplen]
      conv_rhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    refine ⟨((cs.take i).map List.length).sum + j, hlt_p, rfl, ?_⟩
    have htake_len : ((cs.take i).flatMap cycleArcPairs).length = ((cs.take i).map List.length).sum := by
      simp [List.length_flatMap, cycleArcPairs_length]
    have hp_eq : pairs = (cs.take i).flatMap cycleArcPairs ++
        (cycleArcPairs cs[i] ++ (cs.drop (i + 1)).flatMap cycleArcPairs) := by
      dsimp [pairs]
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hle_t : ((cs.take i).flatMap cycleArcPairs).length ≤ ((cs.take i).map List.length).sum + j := by
      rw [htake_len]; omega
    have hsub_t : ((cs.take i).map List.length).sum + j - ((cs.take i).flatMap cycleArcPairs).length = j := by
      rw [htake_len]; omega
    have hget1 : pairs[((cs.take i).map List.length).sum + j]'hlt_p =
        (cycleArcPairs cs[i] ++ (cs.drop (i + 1)).flatMap cycleArcPairs)[j]'(by
          rw [List.length_append, cycleArcPairs_length]; omega) := by
      simp only [hp_eq]
      rw [List.getElem_append_right hle_t]
      simp only [hsub_t]
    rw [hget1, List.getElem_append_left (by rw [cycleArcPairs_length]; exact hj)]
    exact cycleArcPairs_getElem cs[i] j hj
  have hpidx_inj : ∀ v₁ v₂ : Vert (cs.map List.length),
      ((cs.take v₁.1.1).map List.length).sum + v₁.2.1 =
      ((cs.take v₂.1.1).map List.length).sum + v₂.2.1 → v₁ = v₂ := by
    rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq
    dsimp only at heq
    have hi₁' : i₁ < cs.length := by simpa using hi₁
    have hi₂' : i₂ < cs.length := by simpa using hi₂
    have hj₁' : j₁ < cs[i₁].length := by simpa using hj₁
    have hj₂' : j₂ < cs[i₂].length := by simpa using hj₂
    have hmono : ∀ (a b : ℕ) (hab : a < b) (hb : b < cs.length),
        ((cs.take a).map List.length).sum + (cs[a]'(by omega)).length ≤ ((cs.take b).map List.length).sum := by
      intro a b hab hb
      have ha : a < cs.length := by omega
      have h1 : (cs.take b) = cs.take a ++ cs[a]'ha :: (cs.drop (a + 1)).take (b - a - 1) := by
        have htake_add : cs.take b = cs.take a ++ (cs.drop a).take (b - a) := by
          have hb_eq : b = a + (b - a) := by omega
          conv_lhs => rw [hb_eq, List.take_add]
        rw [htake_add]
        congr 1
        have hdrop : cs.drop a = cs[a]'ha :: cs.drop (a + 1) := List.drop_eq_getElem_cons ha
        rw [hdrop]
        cases hba : b - a with
        | zero => omega
        | succ d => rfl
      rw [h1]; simp
    by_cases hlt : i₁ < i₂
    · have := hmono i₁ i₂ hlt hi₂'; omega
    · by_cases hgt : i₂ < i₁
      · have := hmono i₂ i₁ hgt hi₁'; omega
      · have hi : i₁ = i₂ := by omega
        subst hi
        have hj : j₁ = j₂ := by omega
        subst hj; rfl
  have hg_lt : ∀ v : Vert (cs.map List.length),
      (cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2) < (cs.map List.length).sum := by
    intro v
    rcases hflat_get v.1.1 (by simpa using v.1.2) v.2.1 (by simpa using v.2.2) with ⟨pidx, hpidx, _, hpeq⟩
    have hpm : pairs[pidx]'hpidx ∈ pairs := List.getElem_mem hpidx
    have h1 := (hmem _ hpm).1
    rw [hpeq] at h1
    omega
  let g : Vert (cs.map List.length) → Fin (cs.map List.length).sum :=
    fun v => ⟨(cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2), hg_lt v⟩
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ hgv
    rcases hflat_get v₁.1.1 (by simpa using v₁.1.2) v₁.2.1 (by simpa using v₁.2.2) with ⟨p₁, hp₁, he₁, hpe₁⟩
    rcases hflat_get v₂.1.1 (by simpa using v₂.1.2) v₂.2.1 (by simpa using v₂.2.2) with ⟨p₂, hp₂, he₂, hpe₂⟩
    have hfst : (pairs.map Prod.fst)[p₁]'(by simpa using hp₁) = (pairs.map Prod.fst)[p₂]'(by simpa using hp₂) := by
      simp only [List.getElem_map, hpe₁, hpe₂]
      exact congrArg Fin.val hgv
    have hp12 : p₁ = p₂ := (List.Nodup.getElem_inj_iff hndv).mp hfst
    exact hpidx_inj v₁ v₂ (by omega)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [card_vert_eq_sum, Fintype.card_fin]⟩
  let f : Vert (cs.map List.length) ≃ Fin (cs.map List.length).sum := Equiv.ofBijective g hg_bij
  refine ⟨hsum, f, ?_, fun v => rfl⟩
  intro v₁ v₂ hdiff
  have hnext_val : ∀ v : Vert (cs.map List.length),
      (f (next v) : ℕ) = (cs[v.1.1]'(by simpa using v.1.2))[(v.2.1 + 1) % (cs[v.1.1]'(by simpa using v.1.2)).length]'(Nat.mod_lt _ (by
        have := v.2.2; simp at this; omega)) := by
    intro v
    simp only [f, Equiv.ofBijective_apply, g, next]
    have hfr := finRotate_val_eq (cs.map List.length)[v.1] v.2
    congr 1
    by_cases hlt : v.2.1 + 1 < (cs[v.1.1]'(by simpa using v.1.2)).length
    · have hmod : (v.2.1 + 1) % (cs[v.1.1]'(by simpa using v.1.2)).length = v.2.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [hfr, hmod]; split_ifs <;> simp_all
    · have heq : v.2.1 + 1 = (cs[v.1.1]'(by simpa using v.1.2)).length := by have := v.2.2; simp at this; omega
      have hmod : (v.2.1 + 1) % (cs[v.1.1]'(by simpa using v.1.2)).length = 0 := by rw [heq, Nat.mod_self]
      rw [hfr, hmod]; split_ifs <;> simp_all
  rcases hflat_get v₁.1.1 (by simpa using v₁.1.2) v₁.2.1 (by simpa using v₁.2.2) with ⟨p₁, hp₁, he₁, hpe₁⟩
  rcases hflat_get v₂.1.1 (by simpa using v₂.1.2) v₂.2.1 (by simpa using v₂.2.2) with ⟨p₂, hp₂, he₂, hpe₂⟩
  have hdeq : (pairs.map (fun p => p.2 + M - p.1))[p₁]'(by simpa using hp₁) =
              (pairs.map (fun p => p.2 + M - p.1))[p₂]'(by simpa using hp₂) := by
    simp only [List.getElem_map, hpe₁, hpe₂]
    dsimp only at hdiff
    rw [hnext_val v₁, hnext_val v₂] at hdiff
    have h1 := hg_lt v₁; have h2 := hg_lt v₂
    simp only [f, Equiv.ofBijective_apply, g] at hdiff
    omega
  have hp12 : p₁ = p₂ := (List.Nodup.getElem_inj_iff hndd).mp hdeq
  exact hpidx_inj v₁ v₂ (by omega)

lemma hasCycleGDL_of_verifyTableBool (ks : List ℕ) (cs : List (List ℕ))
    (hlen : cs.map List.length = ks) (hok : verifyTableBool ks.sum cs = true) :
    HasCycleGDL ks := by
  subst hlen
  rcases gdl_of_verifyTableBool (cs.map List.length).sum cs hok with ⟨_, f, hf, _⟩
  exact ⟨f, hf⟩

lemma hasStateU_of_verifyTableUBool (ks_free ks_act : List ℕ) (cs : List (List ℕ))
    (hlen : cs.map List.length = ks_free ++ ks_act)
    (hok : verifyTableUBool (ks_free ++ ks_act).sum ks_act.length cs = true) :
    HasStateU ks_free ks_act := by
  unfold verifyTableUBool at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hvt, hsu⟩
  rcases gdl_of_verifyTableBool (ks_free ++ ks_act).sum cs hvt with ⟨hsum, f0, hf0_inj, hf0_eq⟩
  unfold checkStateUBool at hsu
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsu
  rcases hsu with ⟨hk_le, hall_u⟩
  have hclen : cs.length = ks_free.length + ks_act.length := by
    have := congrArg List.length hlen; simpa using this
  have hdrop_eq : cs.length - ks_act.length = ks_free.length := by omega
  have hact_check : ∀ i : Fin ks_act.length,
      ∃ (h2i : 2 ≤ ks_act[i]) (hlt : ks_free.length + i.1 < cs.length)
        (h0 : 0 < (cs[ks_free.length + i.1]'hlt).length)
        (h1 : 1 < (cs[ks_free.length + i.1]'hlt).length),
        (cs[ks_free.length + i.1]'hlt)[0]'h0 = i.1 ∧
        (cs[ks_free.length + i.1]'hlt)[1]'h1 = (ks_free ++ ks_act).sum - 2 - i.1 := by
    intro i
    have hlt : ks_free.length + i.1 < cs.length := by omega
    have hi_chk := hall_u i.1 (List.mem_range.mpr i.2)
    rw [hdrop_eq] at hi_chk
    have hget : (cs.drop ks_free.length)[i.1]? = some (cs[ks_free.length + i.1]'hlt) := by
      simp [List.getElem?_drop]
    rw [hget] at hi_chk
    have hlen_i : (cs[ks_free.length + i.1]'hlt).length = ks_act[i] := by
      have h1 : (cs.map List.length)[ks_free.length + i.1]'(by simpa using hlt) =
          (ks_free ++ ks_act)[ks_free.length + i.1]'(by simp) := by
        simp only [hlen]
      simp only [List.getElem_map, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h1
      exact h1
    cases hc : cs[ks_free.length + i.1]'hlt with
    | nil => simp [hc] at hi_chk
    | cons a tl =>
      cases tl with
      | nil => simp [hc] at hi_chk
      | cons b tl2 =>
        simp only [hc, Bool.and_eq_true, beq_iff_eq] at hi_chk
        have hlen_ge : 2 ≤ ks_act[i] := by rw [← hlen_i, hc]; simp
        refine ⟨hlen_ge, hlt, by rw [hc]; simp, by rw [hc]; simp, ?_, ?_⟩
        · simp [hc, hi_chk.1]
        · simp [hc, hi_chk.2]
  have h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i] := fun i => (hact_check i).1
  -- Transport `f0` along `hlen` without `cases hlen`!
  have hcast : ∀ l₁ l₂ : List ℕ, l₁ = l₂ →
      ∃ e : Vert l₁ ≃ Vert l₂, (∀ v, e (next v) = next (e v)) ∧
        ∀ v : Vert l₂, (e.symm v).1.1 = v.1.1 ∧ (e.symm v).2.1 = v.2.1 := by
    rintro l _ rfl
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  rcases hcast (cs.map List.length) (ks_free ++ ks_act) hlen with ⟨e, he, he_idx⟩
  let f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum :=
    e.symm.trans (f0.trans (finCongr (congrArg List.sum hlen)))
  refine ⟨h2, f, ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have h1 : ∀ v, e.symm (next v) = next (e.symm v) := fun v => by apply e.injective; simp [he]
    have hdiff' : ((f0 (next (e.symm v₁)) : ℕ) : ℤ) - (f0 (e.symm v₁) : ℕ) =
                  ((f0 (next (e.symm v₂)) : ℕ) : ℤ) - (f0 (e.symm v₂) : ℕ) := by
      simpa [f, h1, finCongr] using hdiff
    exact e.symm.injective (hf0_inj hdiff')
  · intro i
    rcases hact_check i with ⟨_, hlt, h0, h1, ha0, ha1⟩
    let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
    have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
      simpa [idx, List.getElem_append_right] using h2 i
    constructor
    · simp only [f, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [hf0_eq]
      rcases he_idx ⟨idx, ⟨0, by omega⟩⟩ with ⟨hi_eq, hj_eq⟩
      simp only [idx] at hi_eq hj_eq
      simp only [hi_eq, hj_eq]
      exact ha0
    · simp only [f, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [hf0_eq]
      rcases he_idx ⟨idx, ⟨1, by omega⟩⟩ with ⟨hi_eq, hj_eq⟩
      simp only [idx] at hi_eq hj_eq
      simp only [hi_eq, hj_eq]
      exact ha1


/-!
## Stage 2: Theorem U (Universal Arbitrary Lengthening), HP Lemmas 2 & 3, and Even-Cycle Stripping

All definitions and lemmas live inside `namespace HertzPicouleau` (zero double-quote characters!).
-/

lemma getElem_cons_zero_of_eq {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < (a :: l).length) (h0 : i = 0) : (a :: l)[i]'hi = a := by
  subst h0; rfl

lemma getElem_cons_succ_of_ne {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < (a :: l).length) (h0 : i ≠ 0) :
    (a :: l)[i]'hi = l[i - 1]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ n => rfl

lemma getElem_cons2_of_ge2 {α : Type*} (a b : α) (l : List α) (i : ℕ)
    (hi : i < (a :: b :: l).length) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (a :: b :: l)[i]'hi = l[i - 2]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => rfl

lemma getElem_cons2_of_eq1 {α : Type*} (a b : α) (l : List α) (i : ℕ)
    (hi : i < (a :: b :: l).length) (h1 : i = 1) :
    (a :: b :: l)[i]'hi = b := by
  subst h1; rfl

lemma vert_ext {ks : List ℕ} {a b : Vert ks} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) :
    a = b := by
  rcases a with ⟨⟨c₁, hc₁⟩, ⟨p₁, hp₁⟩⟩
  rcases b with ⟨⟨c₂, hc₂⟩, ⟨p₂, hp₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2; rfl


lemma theorem_u_lengthen (N : ℕ) (ks_free ks_act es : List ℕ)
    (hsum : es.sum ≤ N) (hlen : es.length = ks_act.length) (hpw : es.Pairwise (· ≥ ·))
    (hU : HasStateU ks_free ks_act) :
    HasCycleGDL (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
  rcases hU with ⟨h2, f, hinj, hact⟩
  exact (hasCycleGDL_iff_hasGDL _).mpr
    (OMA.R_arxiv_1908_11300_R2.theorem_u_lengthen_gdl N ks_free ks_act es hsum hlen hpw h2 f hinj hact)

-- ============================================================================
-- 2.3. Master Even-Cycle Stripping & Odd-Core Reduction
-- ============================================================================

lemma hasCycleGDL_nil : HasCycleGDL [] := by
  let f : Vert [] ≃ Fin ([] : List ℕ).sum :=
    { toFun := fun v => Fin.elim0 v.1
      invFun := fun i => Fin.elim0 i
      left_inv := fun v => Fin.elim0 v.1
      right_inv := fun i => Fin.elim0 i }
  exact ⟨f, fun v => Fin.elim0 v.1⟩


private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private lemma insertDesc_perm_cons (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact (insertDesc_perm_cons x (sortDesc xs)).trans (ih.cons x)

private lemma insertDesc_pairwise (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    rw [List.pairwise_cons] at hl
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact le_trans (hl.1 z hz') h
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hz' : z ∈ x :: ys := (insertDesc_perm_cons x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      · omega
      · exact hl.1 z hzy

private lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise x ih

private lemma zipWith_rep5_eq (os : List ℕ) (hodd : ∀ k ∈ os, 5 ≤ k ∧ k % 2 = 1) :
    List.zipWith (fun a e => a + 2 * e) (List.replicate os.length 5) (os.map (fun k => (k - 5) / 2)) = os := by
  induction os with
  | nil => simp
  | cons a tl ih =>
    have ha := hodd a List.mem_cons_self
    have htl : ∀ k ∈ tl, 5 ≤ k ∧ k % 2 = 1 := fun k hk => hodd k (List.mem_cons_of_mem a hk)
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.zipWith_cons_cons]
    congr 1
    · omega
    · exact ih htl

lemma lengthen_odds5 {ks_free odds5 : List ℕ}
    (hodd : ∀ k ∈ odds5, 5 ≤ k ∧ k % 2 = 1)
    (hU : HasStateU ks_free (List.replicate odds5.length 5)) :
    HasCycleGDL (ks_free ++ odds5) := by
  let os := sortDesc odds5
  have hperm : os.Perm odds5 := sortDesc_perm odds5
  have hlen : os.length = odds5.length := hperm.length_eq
  have hodd_os : ∀ k ∈ os, 5 ≤ k ∧ k % 2 = 1 := fun k hk => hodd k (hperm.subset hk)
  let es := os.map (fun k => (k - 5) / 2)
  have hpw : es.Pairwise (· ≥ ·) := by
    have hpw0 : os.Pairwise (· ≥ ·) := sortDesc_pairwise odds5
    rw [List.pairwise_map]
    exact hpw0.imp (fun {a b} hab => by omega)
  have hU' : HasStateU ks_free (List.replicate os.length 5) := by rwa [hlen]
  have hG := theorem_u_lengthen es.sum ks_free (List.replicate os.length 5) es
    (le_refl _) (by simp [es]) hpw hU'
  rw [zipWith_rep5_eq os hodd_os] at hG
  exact hasCycleGDL_of_perm (List.Perm.append_left ks_free hperm) hG

-- ============================================================================
-- STAGE 3.1: Generic AP-Piece Engine + Pauls & Bernhardsson Queens Permutations
-- ============================================================================

structure APPiece where
  lo  : ℕ
  hi  : ℕ
  sl  : ℤ
  off : ℤ

def APPiece.minVal (p : APPiece) : ℤ :=
  if 0 ≤ p.sl then p.sl * (p.lo : ℤ) + p.off else p.sl * ((p.hi : ℤ) - 1) + p.off

def APPiece.maxVal (p : APPiece) : ℤ :=
  if 0 ≤ p.sl then p.sl * ((p.hi : ℤ) - 1) + p.off else p.sl * (p.lo : ℤ) + p.off

def APPiece.mem (p : APPiece) (d : ℤ) : Prop :=
  ∃ j : ℕ, p.lo ≤ j ∧ j < p.hi ∧ d = p.sl * (j : ℤ) + p.off

/-- Pairwise separation certificate between two AP-pieces (purely linear arithmetic + mod 2/3!). -/
def APPiece.separated (p q : APPiece) : Prop :=
  (p.maxVal < q.minVal) ∨
  (q.maxVal < p.minVal) ∨
  (2 ∣ p.sl ∧ 2 ∣ q.sl ∧ p.off % 2 ≠ q.off % 2) ∨
  (3 ∣ p.sl ∧ 3 ∣ q.sl ∧ p.off % 3 ≠ q.off % 3)

/-- Magnitude bound certificate: every value in `p` has `|d| ≥ h` and `d ≠ 0`. -/
def APPiece.absGe (p : APPiece) (h : ℕ) : Prop :=
  ((h : ℤ) ≤ p.minVal ∧ 1 ≤ p.minVal) ∨ (p.maxVal ≤ -(h : ℤ) ∧ p.maxVal ≤ -1)

/-- Non-degeneracy certificate: either slope is nonzero, or piece has at most 1 index. -/
def APPiece.injectiveOn (p : APPiece) : Prop :=
  p.sl ≠ 0 ∨ p.hi ≤ p.lo + 1

lemma APPiece.bounds_of_mem {p : APPiece} {d : ℤ} (h : p.mem d) :
    p.minVal ≤ d ∧ d ≤ p.maxVal := by
  rcases h with ⟨j, hlo, hhi, rfl⟩
  simp only [APPiece.minVal, APPiece.maxVal]
  split_ifs with hsl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma APPiece.disjoint_of_separated {p q : APPiece} (hsep : p.separated q)
    {d : ℤ} (hp : p.mem d) (hq : q.mem d) : False := by
  have hb1 := p.bounds_of_mem hp
  have hb2 := q.bounds_of_mem hq
  rcases hsep with hlt | hgt | ⟨⟨a, ha⟩, ⟨b, hb⟩, hmod⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, hmod⟩
  · omega
  · omega
  · rcases hp with ⟨j1, _, _, hd1⟩; rcases hq with ⟨j2, _, _, hd2⟩
    rw [ha] at hd1; rw [hb] at hd2
    have hm1 : (2 * a * (j1 : ℤ)) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have hm2 : (2 * b * (j2 : ℤ)) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
    omega
  · rcases hp with ⟨j1, _, _, hd1⟩; rcases hq with ⟨j2, _, _, hd2⟩
    rw [ha] at hd1; rw [hb] at hd2
    have hm1 : (3 * a * (j1 : ℤ)) % 3 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 3 _
    have hm2 : (3 * b * (j2 : ℤ)) % 3 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 3 _
    omega

lemma APPiece.abs_ge_of_absGe {p : APPiece} {h : ℕ} (ha : p.absGe h)
    {d : ℤ} (hp : p.mem d) : (h : ℤ) ≤ |d| ∧ d ≠ 0 := by
  have hb := p.bounds_of_mem hp
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rw [abs_of_nonneg (by omega)]; omega
    · omega
  · constructor
    · rw [abs_of_neg (by omega)]; omega
    · omega

lemma APPiece.index_eq_of_eval_eq {p : APPiece} (hinj : p.injectiveOn)
    {j1 j2 : ℕ} (h1lo : p.lo ≤ j1) (h1hi : j1 < p.hi)
    (h2lo : p.lo ≤ j2) (h2hi : j2 < p.hi)
    (heq : p.sl * (j1 : ℤ) + p.off = p.sl * (j2 : ℤ) + p.off) : j1 = j2 := by
  rcases hinj with hsl | hsing
  · have : p.sl * (j1 : ℤ) = p.sl * (j2 : ℤ) := by omega
    have hjeq : (j1 : ℤ) = (j2 : ℤ) := mul_left_cancel₀ hsl this
    omega
  · omega

-- ----------------------------------------------------------------------------
-- Pure Pauls & Bernhardsson Modular Queens Permutations on Fin p
-- ----------------------------------------------------------------------------

/-- Pure Pauls permutation (2 linear pieces), valid for all `p ≥ 4` (diagonal-free for `p % 6 ∉ {2, 3}`). -/
def paulsRaw (p j : ℕ) : ℕ :=
  let h := p / 2
  if j < h then 2 * j + 1 else 2 * (j - h)

lemma paulsRaw_lt {p j : ℕ} (hj : j < p) : paulsRaw p j < p := by
  simp only [paulsRaw]; split_ifs <;> omega

lemma paulsRaw_inj {p j1 j2 : ℕ}
    (heq : paulsRaw p j1 = paulsRaw p j2) : j1 = j2 := by
  simp only [paulsRaw] at heq; split_ifs at heq <;> omega

/-- Bernhardsson permutation for `p % 6 = 2`, `p ≥ 8` (4 linear pieces). -/
def bernEvenRaw (p j : ℕ) : ℕ :=
  let m := p / 2
  let c := m / 2 + 1
  if j < c then 2 * j + (m - 1)
  else if j < m then 2 * j - (m + 1)
  else if j < p - c then 2 * j + 2 - m
  else 2 * j + 2 - 3 * m

lemma bernEvenRaw_lt {p j : ℕ} (_hp : 8 ≤ p) (hmod : p % 6 = 2) (hj : j < p) :
    bernEvenRaw p j < p := by
  simp only [bernEvenRaw]; split_ifs <;> omega

lemma bernEvenRaw_inj {p j1 j2 : ℕ} (hp : 8 ≤ p) (hmod : p % 6 = 2)
    (h1 : j1 < p) (h2 : j2 < p) (heq : bernEvenRaw p j1 = bernEvenRaw p j2) : j1 = j2 := by
  let m := p / 2
  let c := m / 2 + 1
  have hm2 : p = 2 * m := by omega
  have hcm : m + 1 ≤ 2 * c := by omega
  have hpc : 3 * m ≤ 2 * (p - c) + 2 := by omega
  have heq' : (if j1 < c then 2 * j1 + (m - 1)
               else if j1 < m then 2 * j1 - (m + 1)
               else if j1 < p - c then 2 * j1 + 2 - m
               else 2 * j1 + 2 - 3 * m) =
              (if j2 < c then 2 * j2 + (m - 1)
               else if j2 < m then 2 * j2 - (m + 1)
               else if j2 < p - c then 2 * j2 + 2 - m
               else 2 * j2 + 2 - 3 * m) := heq
  split_ifs at heq' <;> omega

/-- Bernhardsson permutation for `p % 6 = 3`, `p ≥ 9` (5 linear pieces). -/
def bernOddRaw (p j : ℕ) : ℕ :=
  if j < p - 1 then bernEvenRaw (p - 1) j else p - 1

lemma bernOddRaw_lt {p j : ℕ} (hp : 9 ≤ p) (hmod : p % 6 = 3) (hj : j < p) :
    bernOddRaw p j < p := by
  simp only [bernOddRaw]
  split_ifs with h
  · have := bernEvenRaw_lt (p := p - 1) (by omega) (by omega) h; omega
  · omega

lemma bernOddRaw_inj {p j1 j2 : ℕ} (hp : 9 ≤ p) (hmod : p % 6 = 3)
    (h1 : j1 < p) (h2 : j2 < p) (heq : bernOddRaw p j1 = bernOddRaw p j2) : j1 = j2 := by
  simp only [bernOddRaw] at heq
  by_cases ha : j1 < p - 1 <;> by_cases hb : j2 < p - 1
  · rw [if_pos ha, if_pos hb] at heq
    exact bernEvenRaw_inj (p := p - 1) (by omega) (by omega) ha hb heq
  · rw [if_pos ha, if_neg hb] at heq
    have := bernEvenRaw_lt (p := p - 1) (by omega) (by omega) ha; omega
  · rw [if_neg ha, if_pos hb] at heq
    have := bernEvenRaw_lt (p := p - 1) (by omega) (by omega) hb; omega
  · omega

/-- Unified queens permutation raw map on `{0 .. p-1}` with symmetry `s ∈ {0, 1, 2, 3}`. -/
def queensRawBase (p j : ℕ) : ℕ :=
  if p % 6 = 2 then bernEvenRaw p j
  else if p % 6 = 3 then bernOddRaw p j
  else paulsRaw p j

lemma queensRawBase_lt {p j : ℕ} (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) : queensRawBase p j < p := by
  simp only [queensRawBase]
  split_ifs with h2 h3
  · exact bernEvenRaw_lt (hp2 h2) h2 hj
  · exact bernOddRaw_lt (hp3 h3) h3 hj
  · exact paulsRaw_lt hj

lemma queensRawBase_inj {p j1 j2 : ℕ} (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (h1 : j1 < p) (h2 : j2 < p)
    (heq : queensRawBase p j1 = queensRawBase p j2) : j1 = j2 := by
  simp only [queensRawBase] at heq
  split_ifs at heq with h2m h3m
  · exact bernEvenRaw_inj (hp2 h2m) h2m h1 h2 heq
  · exact bernOddRaw_inj (hp3 h3m) h3m h1 h2 heq
  · exact paulsRaw_inj heq

def queensSym (p : ℕ) (s : Fin 4) (j : ℕ) : ℕ :=
  match s.1 with
  | 0 => queensRawBase p j
  | 1 => p - 1 - queensRawBase p j
  | 2 => queensRawBase p (p - 1 - j)
  | _ => p - 1 - queensRawBase p (p - 1 - j)

lemma queensSym_lt {p j : ℕ} (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) : queensSym p s j < p := by
  have hlt1 := queensRawBase_lt hp2 hp3 hj
  have hlt2 := queensRawBase_lt hp2 hp3 (j := p - 1 - j) (by omega)
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact hlt1
  | 1 => simp only [queensSym]; omega
  | 2 => exact hlt2
  | 3 => simp only [queensSym]; omega
  | n + 4 => omega

lemma queensSym_inj {p j1 j2 : ℕ} (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (h1 : j1 < p) (h2 : j2 < p)
    (heq : queensSym p s j1 = queensSym p s j2) : j1 = j2 := by
  have hlt1 := queensRawBase_lt hp2 hp3 h1
  have hlt2 := queensRawBase_lt hp2 hp3 h2
  have hlt1' := queensRawBase_lt hp2 hp3 (j := p - 1 - j1) (by omega)
  have hlt2' := queensRawBase_lt hp2 hp3 (j := p - 1 - j2) (by omega)
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact queensRawBase_inj hp2 hp3 h1 h2 heq
  | 1 => simp only [queensSym] at heq; exact queensRawBase_inj hp2 hp3 h1 h2 (by omega)
  | 2 =>
    simp only [queensSym] at heq
    have := queensRawBase_inj hp2 hp3 (j1 := p - 1 - j1) (j2 := p - 1 - j2) (by omega) (by omega) heq
    omega
  | 3 =>
    simp only [queensSym] at heq
    have := queensRawBase_inj hp2 hp3 (j1 := p - 1 - j1) (j2 := p - 1 - j2) (by omega) (by omega) (by omega)
    omega
  | n + 4 => omega

/-- Generic band mode: `0 = id`, `1 = rev`, `2 = queensSym p s`. -/
def bandMap (p : ℕ) (md : Fin 3) (s : Fin 4) (j : ℕ) : ℕ :=
  match md.1 with
  | 0 => j
  | 1 => p - 1 - j
  | _ => queensSym p s j

lemma bandMap_lt {p j : ℕ} (md : Fin 3) (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) : bandMap p md s j < p := by
  rcases md with ⟨mv, hmv⟩
  match mv with
  | 0 => exact hj
  | 1 => simp only [bandMap]; omega
  | 2 => exact queensSym_lt s hp2 hp3 hj
  | n + 3 => omega

lemma bandMap_inj {p j1 j2 : ℕ} (md : Fin 3) (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (h1 : j1 < p) (h2 : j2 < p)
    (heq : bandMap p md s j1 = bandMap p md s j2) : j1 = j2 := by
  rcases md with ⟨mv, hmv⟩
  match mv with
  | 0 => exact heq
  | 1 => simp only [bandMap] at heq; omega
  | 2 => exact queensSym_inj s hp2 hp3 h1 h2 heq
  | n + 3 => omega

/-- Value of vertex in band of size `p` starting at `L`. -/
def bandVal (p L Mm1 : ℕ) (isLast m1End : Bool) (md : Fin 3) (s : Fin 4) (j : ℕ) : ℕ :=
  if !isLast then L + bandMap p md s j
  else match md.1 with
  | 2 =>
    let v := queensSym p s j
    if v = p - 1 then Mm1 else L + v
  | 0 =>
    if m1End then (if j = p - 1 then Mm1 else L + j)
    else (if j = 0 then Mm1 else L + (j - 1))
  | _ =>
    if m1End then (if j = p - 1 then Mm1 else L + (p - 2 - j))
    else (if j = 0 then Mm1 else L + (p - 1 - j))

lemma bandVal_mem {p L Mm1 j : ℕ} {isLast m1End : Bool} {md : Fin 3} {s : Fin 4}
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) :
    (isLast = false ∧ L ≤ bandVal p L Mm1 isLast m1End md s j ∧ bandVal p L Mm1 isLast m1End md s j < L + p) ∨
    (isLast = true ∧ ((L ≤ bandVal p L Mm1 isLast m1End md s j ∧ bandVal p L Mm1 isLast m1End md s j < L + p - 1) ∨
                      bandVal p L Mm1 isLast m1End md s j = Mm1)) := by
  cases isLast with
  | false =>
    left
    have hlt := bandMap_lt md s hp2 hp3 hj
    simp only [bandVal, Bool.not_false, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  | true =>
    right; refine ⟨rfl, ?_⟩
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases m1End <;> split_ifs <;> omega
    | 1 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases m1End <;> split_ifs <;> omega
    | 2 =>
      have hlt := queensSym_lt s hp2 hp3 hj
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    | n + 3 => omega

lemma bandVal_inj {p L Mm1 j1 j2 : ℕ} {isLast m1End : Bool} {md : Fin 3} {s : Fin 4}
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hMm1 : L + p - 1 ≤ Mm1)
    (h1 : j1 < p) (h2 : j2 < p)
    (heq : bandVal p L Mm1 isLast m1End md s j1 = bandVal p L Mm1 isLast m1End md s j2) :
    j1 = j2 := by
  cases isLast with
  | false =>
    simp only [bandVal, Bool.not_false, ↓reduceIte] at heq
    exact bandMap_inj md s hp2 hp3 h1 h2 (by omega)
  | true =>
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      cases m1End <;> split_ifs at heq <;> omega
    | 1 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      cases m1End <;> split_ifs at heq <;> omega
    | 2 =>
      have hlt1 := queensSym_lt s hp2 hp3 h1
      have hlt2 := queensSym_lt s hp2 hp3 h2
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      split_ifs at heq with ha hb
      · exact queensSym_inj s hp2 hp3 h1 h2 (by omega)
      · omega
      · omega
      · exact queensSym_inj s hp2 hp3 h1 h2 (by omega)
    | n + 3 => omega

-- ============================================================================
-- COMPACT STAGE 3.2: Master Generic Band-Graph State U Builder (`~11 KiB`, down from 39.6 KiB!)
-- ============================================================================

lemma inj_of_tag {α β γ : Type*} (f : α → β) (tag : α → γ) (reg : β → γ)
    (hreg : ∀ a, reg (f a) = tag a)
    (hloc : ∀ a₁ a₂, tag a₁ = tag a₂ → f a₁ = f a₂ → a₁ = a₂) :
    Function.Injective f := fun a₁ a₂ h =>
  hloc a₁ a₂ (by rw [← hreg a₁, ← hreg a₂, h]) h

lemma pair_idx_eq_of_pairwise_separated {α : Type*} {l : List (α × APPiece)}
    (hpw : (l.map Prod.snd).Pairwise APPiece.separated)
    {i j : Fin l.length} {d : ℤ}
    (hi : (l[i]).2.mem d) (hj : (l[j]).2.mem d) : i = j := by
  have hpw' := List.pairwise_iff_getElem.mp hpw
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact APPiece.disjoint_of_separated (by simpa using hpw' i.1 j.1 (by simp) (by simp) hlt) hi hj
  · exact APPiece.disjoint_of_separated (by simpa using hpw' j.1 i.1 (by simp) (by simp) hgt) hj hi

def bandArcDiff (M p1 : ℕ) (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ → ℕ) (kind : Fin 13) (j : ℕ) : ℤ :=
  match kind.1 with
  | 0  => ((M - 2 - j : ℕ) : ℤ) - (j : ℤ)
  | 1  => (x1 j : ℤ) - ((M - 2 - j : ℕ) : ℤ)
  | 2  => (y1 j : ℤ) - (x1 j : ℤ)
  | 3  => (z1 j : ℤ) - (y1 j : ℤ)
  | 4  => (j : ℤ) - (z1 j : ℤ)
  | 5  => ((M - 2 - (p1 + j) : ℕ) : ℤ) - ((p1 + j : ℕ) : ℤ)
  | 6  => (x2 j : ℤ) - ((M - 2 - (p1 + j) : ℕ) : ℤ)
  | 7  => (y2 j : ℤ) - (x2 j : ℤ)
  | 8  => (z2 j : ℤ) - (y2 j : ℤ)
  | 9  => ((p1 + j : ℕ) : ℤ) - (z2 j : ℤ)
  | 10 => (y3 j : ℤ) - (x3 j : ℤ)
  | 11 => (z3 j : ℤ) - (y3 j : ℤ)
  | _  => (x3 j : ℤ) - (z3 j : ℤ)

set_option maxHeartbeats 800000 in
lemma hasStateU_of_bandData
    {ks_H : List ℕ} (hG : HasCycleGDL ks_H)
    (a p1 p2 L_H : ℕ)
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ → ℕ)
    (hLH_lo : p1 + p2 ≤ L_H)
    (hLH_hi : L_H + ks_H.sum + (p1 + p2) + 1 ≤ 3 * a + 5 * (p1 + p2) + ks_H.sum)
    (reg : ℕ → Fin 12)
    (hreg_bot : ∀ i < p1 + p2, reg i = 0)
    (hreg_top : ∀ i < p1 + p2, reg (3 * a + 5 * (p1 + p2) + ks_H.sum - 2 - i) = 1)
    (hreg_H   : ∀ u < ks_H.sum, reg (L_H + u) = 2)
    (hx1_lt : ∀ j < p1, x1 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hx1_reg : ∀ j < p1, reg (x1 j) = 3)
    (hx1_inj : ∀ j1 < p1, ∀ j2 < p1, x1 j1 = x1 j2 → j1 = j2)
    (hy1_lt : ∀ j < p1, y1 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hy1_reg : ∀ j < p1, reg (y1 j) = 4)
    (hy1_inj : ∀ j1 < p1, ∀ j2 < p1, y1 j1 = y1 j2 → j1 = j2)
    (hz1_lt : ∀ j < p1, z1 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hz1_reg : ∀ j < p1, reg (z1 j) = 5)
    (hz1_inj : ∀ j1 < p1, ∀ j2 < p1, z1 j1 = z1 j2 → j1 = j2)
    (hx2_lt : ∀ j < p2, x2 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hx2_reg : ∀ j < p2, reg (x2 j) = 6)
    (hx2_inj : ∀ j1 < p2, ∀ j2 < p2, x2 j1 = x2 j2 → j1 = j2)
    (hy2_lt : ∀ j < p2, y2 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hy2_reg : ∀ j < p2, reg (y2 j) = 7)
    (hy2_inj : ∀ j1 < p2, ∀ j2 < p2, y2 j1 = y2 j2 → j1 = j2)
    (hz2_lt : ∀ j < p2, z2 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hz2_reg : ∀ j < p2, reg (z2 j) = 8)
    (hz2_inj : ∀ j1 < p2, ∀ j2 < p2, z2 j1 = z2 j2 → j1 = j2)
    (hx3_lt : ∀ j < a, x3 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hx3_reg : ∀ j < a, reg (x3 j) = 9)
    (hx3_inj : ∀ j1 < a, ∀ j2 < a, x3 j1 = x3 j2 → j1 = j2)
    (hy3_lt : ∀ j < a, y3 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hy3_reg : ∀ j < a, reg (y3 j) = 10)
    (hy3_inj : ∀ j1 < a, ∀ j2 < a, y3 j1 = y3 j2 → j1 = j2)
    (hz3_lt : ∀ j < a, z3 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hz3_reg : ∀ j < a, reg (z3 j) = 11)
    (hz3_inj : ∀ j1 < a, ∀ j2 < a, z3 j1 = z3 j2 → j1 = j2)
    (pcs : List (Fin 13 × APPiece))
    (hpcs_sep : (pcs.map Prod.snd).Pairwise APPiece.separated)
    (hpcs_abs : ∀ kp ∈ pcs, kp.2.absGe ks_H.sum)
    (hpcs_inj : ∀ kp ∈ pcs, kp.2.injectiveOn)
    (hcov : ∀ (kind : Fin 13) (j : ℕ),
      (kind.1 < 5 → j < p1) → (5 ≤ kind.1 → kind.1 < 10 → j < p2) → (10 ≤ kind.1 → j < a) →
      ∃ idx : Fin pcs.length,
        (pcs[idx]).1 = kind ∧ (pcs[idx]).2.lo ≤ j ∧ j < (pcs[idx]).2.hi ∧
        bandArcDiff (3 * a + 5 * (p1 + p2) + ks_H.sum) p1 x1 y1 z1 x2 y2 z2 x3 y3 z3 kind j =
          (pcs[idx]).2.sl * (j : ℤ) + (pcs[idx]).2.off) :
    HasStateU (ks_H ++ List.replicate a 3) (List.replicate (p1 + p2) 5) := by
  rcases hG with ⟨fH, hfH_inj⟩
  let h := ks_H.sum; let b := p1 + p2; let M := 3 * a + 5 * b + h; let nH := ks_H.length
  let ks' := (ks_H ++ List.replicate a 3) ++ List.replicate b 5
  have hsum' : ks'.sum = M := by simp only [ks', M, h, b, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hks'_H : ∀ (c : Fin ks'.length) (hc : c.1 < nH), ks'[c] = ks_H[c.1]'hc := fun c hc => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hc]
  have hks'_3 : ∀ (c : Fin ks'.length) (h1 : ¬ c.1 < nH) (h2 : c.1 < nH + a), ks'[c] = 3 := fun c h1 h2 => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by dsimp only [nH] at h1; omega), List.getElem_replicate]
  have hks'_5 : ∀ (c : Fin ks'.length) (h2 : ¬ c.1 < nH + a), ks'[c] = 5 := fun c h2 => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  let gVal : Vert ks' → ℕ := fun v =>
    if h1 : v.1.1 < nH then
      L_H + (fH ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by have hv := v.2.2; have hL := hks'_H v.1 h1; simp only [Fin.getElem_fin] at hv hL ⊢; omega⟩⟩ : ℕ)
    else if v.1.1 < nH + a then
      let j := v.1.1 - nH
      if v.2.1 = 0 then x3 j else if v.2.1 = 1 then y3 j else z3 j
    else
      let i := v.1.1 - (nH + a)
      if v.2.1 = 0 then i else if v.2.1 = 1 then M - 2 - i
      else if i < p1 then (if v.2.1 = 2 then x1 i else if v.2.1 = 3 then y1 i else z1 i)
      else (if v.2.1 = 2 then x2 (i - p1) else if v.2.1 = 3 then y2 (i - p1) else z2 (i - p1))
  let vTag : Vert ks' → Fin 12 := fun v =>
    if v.1.1 < nH then 2
    else if v.1.1 < nH + a then (if v.2.1 = 0 then 9 else if v.2.1 = 1 then 10 else 11)
    else if v.2.1 = 0 then 0 else if v.2.1 = 1 then 1
    else if v.1.1 - (nH + a) < p1 then (if v.2.1 = 2 then 3 else if v.2.1 = 3 then 4 else 5)
    else (if v.2.1 = 2 then 6 else if v.2.1 = 3 then 7 else 8)
  have hgVal_lt : ∀ v : Vert ks', gVal v < M := by
    intro v; have hv1 := v.1.2; simp only [ks', List.length_append, List.length_replicate] at hv1; dsimp only [gVal]
    by_cases h1 : v.1.1 < nH
    · rw [dif_pos h1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fH _).2 L_H) (by omega)
    · rw [dif_neg h1]; by_cases h2 : v.1.1 < nH + a
      · rw [if_pos h2]; split_ifs
        · exact hx3_lt _ (by omega)
        · exact hy3_lt _ (by omega)
        · exact hz3_lt _ (by omega)
      · rw [if_neg h2]; by_cases p0 : v.2.1 = 0
        · rw [if_pos p0]; omega
        · rw [if_neg p0]; by_cases p1' : v.2.1 = 1
          · rw [if_pos p1']; omega
          · rw [if_neg p1']; by_cases hp : v.1.1 - (nH + a) < p1
            · rw [if_pos hp]; split_ifs
              · exact hx1_lt _ hp
              · exact hy1_lt _ hp
              · exact hz1_lt _ hp
            · rw [if_neg hp]; split_ifs
              · exact hx2_lt _ (by omega)
              · exact hy2_lt _ (by omega)
              · exact hz2_lt _ (by omega)
  have hreg_eq : ∀ v : Vert ks', reg (gVal v) = vTag v := by
    intro v; have hv1 := v.1.2; simp only [ks', List.length_append, List.length_replicate] at hv1; dsimp only [gVal, vTag]
    by_cases h1 : v.1.1 < nH
    · rw [dif_pos h1, if_pos h1]; exact hreg_H _ (fH _).2
    · rw [dif_neg h1, if_neg h1]
      by_cases h2 : v.1.1 < nH + a
      · rw [if_pos h2, if_pos h2]; split_ifs
        · exact hx3_reg _ (by omega)
        · exact hy3_reg _ (by omega)
        · exact hz3_reg _ (by omega)
      · rw [if_neg h2, if_neg h2]
        by_cases p0 : v.2.1 = 0
        · rw [if_pos p0, if_pos p0]; exact hreg_bot _ (by omega)
        · rw [if_neg p0, if_neg p0]; by_cases p1' : v.2.1 = 1
          · rw [if_pos p1', if_pos p1']; exact hreg_top _ (by omega)
          · rw [if_neg p1', if_neg p1']; by_cases hp : v.1.1 - (nH + a) < p1
            · rw [if_pos hp, if_pos hp]; split_ifs
              · exact hx1_reg _ hp
              · exact hy1_reg _ hp
              · exact hz1_reg _ hp
            · rw [if_neg hp, if_neg hp]; split_ifs
              · exact hx2_reg _ (by omega)
              · exact hy2_reg _ (by omega)
              · exact hz2_reg _ (by omega)
  have hgVal_inj : Function.Injective gVal := by
    refine inj_of_tag gVal vTag reg hreg_eq ?_
    intro v₁ v₂ htag heq
    have hv1 := v₁.1.2; have hv2 := v₂.1.2; simp only [ks', List.length_append, List.length_replicate] at hv1 hv2
    have hp1v := v₁.2.2; have hp2v := v₂.2.2
    dsimp only [vTag] at htag; dsimp only [gVal] at heq
    by_cases h1 : v₁.1.1 < nH <;> by_cases k1 : v₂.1.1 < nH
    · rw [dif_pos h1, dif_pos k1] at heq
      let u₁ : Vert ks_H := ⟨⟨v₁.1.1, h1⟩, ⟨v₁.2.1, by have hL := hks'_H v₁.1 h1; simp only [Fin.getElem_fin] at hp1v hL ⊢; omega⟩⟩
      let u₂ : Vert ks_H := ⟨⟨v₂.1.1, k1⟩, ⟨v₂.2.1, by have hL := hks'_H v₂.1 k1; simp only [Fin.getElem_fin] at hp2v hL ⊢; omega⟩⟩
      change L_H + (fH u₁ : ℕ) = L_H + (fH u₂ : ℕ) at heq
      have hu : u₁ = u₂ := fH.injective (Fin.ext (by omega))
      exact vert_ext (congrArg (fun x => x.1.1) hu) (congrArg (fun x => x.2.1) hu)
    · rw [if_pos h1, if_neg k1] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · rw [if_neg h1, if_pos k1] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · rw [dif_neg h1, dif_neg k1] at heq; rw [if_neg h1, if_neg k1] at htag
      by_cases h2 : v₁.1.1 < nH + a <;> by_cases k2 : v₂.1.1 < nH + a
      · rw [if_pos h2, if_pos k2] at heq htag
        have hl1 := hks'_3 v₁.1 h1 h2; have hl2 := hks'_3 v₂.1 k1 k2; simp only [Fin.getElem_fin] at hp1v hp2v hl1 hl2
        split_ifs at heq htag <;> try exact absurd htag (by decide)
        · have := hx3_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
        · have := hy3_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
        · have := hz3_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
      · rw [if_pos h2, if_neg k2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
      · rw [if_neg h2, if_pos k2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
      · rw [if_neg h2, if_neg k2] at heq htag
        have hl1 := hks'_5 v₁.1 h2; have hl2 := hks'_5 v₂.1 k2; simp only [Fin.getElem_fin] at hp1v hp2v hl1 hl2
        by_cases p01 : v₁.2.1 = 0 <;> by_cases p02 : v₂.2.1 = 0
        · rw [if_pos p01, if_pos p02] at heq; exact vert_ext (by omega) (by omega)
        · rw [if_pos p01, if_neg p02] at htag; split_ifs at htag <;> exact absurd htag (by decide)
        · rw [if_neg p01, if_pos p02] at htag; split_ifs at htag <;> exact absurd htag (by decide)
        · rw [if_neg p01, if_neg p02] at heq htag
          by_cases p11 : v₁.2.1 = 1 <;> by_cases p12 : v₂.2.1 = 1
          · rw [if_pos p11, if_pos p12] at heq; exact vert_ext (by omega) (by omega)
          · rw [if_pos p11, if_neg p12] at htag; split_ifs at htag <;> exact absurd htag (by decide)
          · rw [if_neg p11, if_pos p12] at htag; split_ifs at htag <;> exact absurd htag (by decide)
          · rw [if_neg p11, if_neg p12] at heq htag
            by_cases f1 : v₁.1.1 - (nH + a) < p1 <;> by_cases f2 : v₂.1.1 - (nH + a) < p1
            · rw [if_pos f1, if_pos f2] at heq htag; split_ifs at heq htag <;> try exact absurd htag (by decide)
              · have := hx1_inj _ f1 _ f2 heq; exact vert_ext (by omega) (by omega)
              · have := hy1_inj _ f1 _ f2 heq; exact vert_ext (by omega) (by omega)
              · have := hz1_inj _ f1 _ f2 heq; exact vert_ext (by omega) (by omega)
            · rw [if_pos f1, if_neg f2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
            · rw [if_neg f1, if_pos f2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
            · rw [if_neg f1, if_neg f2] at heq htag; split_ifs at heq htag <;> try exact absurd htag (by decide)
              · have := hx2_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
              · have := hy2_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
              · have := hz2_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hsum']; exact hgVal_lt v⟩
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr
      ⟨fun _ _ h => hgVal_inj (congrArg Fin.val h), by rw [card_vert_eq_sum, Fintype.card_fin]⟩)
  have harc : ∀ v : Vert ks',
      (∃ u : Vert ks_H, v.1.1 = u.1.1 ∧ v.2.1 = u.2.1 ∧
        ((gVal (next v) : ℤ) - gVal v) = ((fH (next u) : ℕ) : ℤ) - (fH u : ℕ)) ∨
      (∃ (kind : Fin 13) (j : ℕ),
        (kind.1 < 5 → j < p1 ∧ v.1.1 = nH + a + j ∧ v.2.1 = kind.1) ∧
        (5 ≤ kind.1 → kind.1 < 10 → j < p2 ∧ v.1.1 = nH + a + p1 + j ∧ v.2.1 = kind.1 - 5) ∧
        (10 ≤ kind.1 → j < a ∧ v.1.1 = nH + j ∧ v.2.1 = kind.1 - 10) ∧
        ((gVal (next v) : ℤ) - gVal v) = bandArcDiff M p1 x1 y1 z1 x2 y2 z2 x3 y3 z3 kind j) := by
    intro v; have hv1 := v.1.2; have hv2 := v.2.2; simp only [ks', List.length_append, List.length_replicate] at hv1
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    by_cases h1 : v.1.1 < nH
    · left; have hL := hks'_H v.1 h1
      let u : Vert ks_H := ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by simp only [Fin.getElem_fin] at hv2 hL ⊢; omega⟩⟩
      refine ⟨u, rfl, rfl, ?_⟩
      have hg1 : gVal v = L_H + (fH u : ℕ) := by dsimp only [gVal]; rw [dif_pos h1]
      have hg2 : gVal (next v) = L_H + (fH (next u) : ℕ) := by
        dsimp only [gVal]; rw [dif_pos (show (next v).1.1 < nH from h1)]
        congr 1; apply congrArg (fun x : Vert ks_H => (fH x : ℕ))
        refine vert_ext (a := _) (b := _) rfl ?_
        dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin]
        by_cases hlt : v.2.1 + 1 < ks'[v.1.1]'v.1.2
        · rw [if_pos hlt, if_pos (by simp only [Fin.getElem_fin] at hL; omega)]
        · rw [if_neg hlt, if_neg (by simp only [Fin.getElem_fin] at hL; omega)]
      omega
    · right; by_cases h2 : v.1.1 < nH + a
      · have hL := hks'_3 v.1 h1 h2; simp only [Fin.getElem_fin] at hv2 hL
        have hgv : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then x3 (v.1.1 - nH) else if w.2.1 = 1 then y3 (v.1.1 - nH) else z3 (v.1.1 - nH) := fun w hw => by
          have hw1 := congrArg Fin.val hw; dsimp only [gVal]; rw [dif_neg (by omega), if_pos (by omega), hw1]
        have hg1 := hgv v rfl; have hg2 := hgv (next v) rfl
        rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 by omega) with vp | vp | vp
        · refine ⟨10, v.1.1 - nH, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, ?_⟩
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by simp only [Fin.getElem_fin]; omega)]; omega
          rw [hg1, hg2, vp, hnp]; rfl
        · refine ⟨11, v.1.1 - nH, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, ?_⟩
          have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by simp only [Fin.getElem_fin]; omega)]; omega
          rw [hg1, hg2, vp, hnp]; rfl
        · refine ⟨12, v.1.1 - nH, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, ?_⟩
          have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg (by simp only [Fin.getElem_fin]; omega)]
          rw [hg1, hg2, vp, hnp]; rfl
      · have hL := hks'_5 v.1 h2; simp only [Fin.getElem_fin] at hv2 hL
        by_cases hp1i : v.1.1 - (nH + a) < p1
        · have hgv : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then v.1.1 - (nH + a) else if w.2.1 = 1 then M - 2 - (v.1.1 - (nH + a))
              else if w.2.1 = 2 then x1 (v.1.1 - (nH + a)) else if w.2.1 = 3 then y1 (v.1.1 - (nH + a)) else z1 (v.1.1 - (nH + a)) := fun w hw => by
            have hw1 := congrArg Fin.val hw; dsimp only [gVal]; rw [dif_neg (by omega), if_neg (by omega), hw1]; split_ifs <;> rfl
          have hg1 := hgv v rfl; have hg2 := hgv (next v) rfl
          have hnp : (next v).2.1 = (v.2.1 + 1) % 5 := by rw [hnv]; simp only [Fin.getElem_fin]; split_ifs <;> omega
          refine ⟨⟨v.2.1, by omega⟩, v.1.1 - (nH + a), fun _ => ⟨hp1i, by omega, rfl⟩, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega, ?_⟩
          rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 = 3 ∨ v.2.1 = 4 by omega) with vp | vp | vp | vp | vp <;>
            (simp only [hg1, hg2, hnp, vp, bandArcDiff]; rfl)
        · have hgv : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then p1 + (v.1.1 - (nH + a) - p1) else if w.2.1 = 1 then M - 2 - (p1 + (v.1.1 - (nH + a) - p1))
              else if w.2.1 = 2 then x2 (v.1.1 - (nH + a) - p1) else if w.2.1 = 3 then y2 (v.1.1 - (nH + a) - p1) else z2 (v.1.1 - (nH + a) - p1) := fun w hw => by
            have hw1 := congrArg Fin.val hw; have hi_eq : p1 + (v.1.1 - (nH + a) - p1) = v.1.1 - (nH + a) := by omega
            dsimp only [gVal]; rw [dif_neg (by omega), if_neg (by omega), hw1]; split_ifs <;> first | exact hi_eq.symm | (rw [hi_eq]) | rfl
          have hg1 := hgv v rfl; have hg2 := hgv (next v) rfl
          have hnp : (next v).2.1 = (v.2.1 + 1) % 5 := by rw [hnv]; simp only [Fin.getElem_fin]; split_ifs <;> omega
          refine ⟨⟨5 + v.2.1, by omega⟩, v.1.1 - (nH + a) - p1, fun h => by dsimp only at h; omega, fun _ _ => ⟨by omega, by omega, by dsimp only; omega⟩, fun h => by dsimp only at h; omega, ?_⟩
          rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 = 3 ∨ v.2.1 = 4 by omega) with vp | vp | vp | vp | vp <;>
            (simp only [hg1, hg2, hnp, vp, bandArcDiff]; rfl)
  refine ⟨fun i => by simp, f', ?_, fun i => ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := hdiff
    rcases harc v₁ with ⟨u₁, hc₁, hp₁, hd₁⟩ | ⟨k₁, j₁, hk₁a, hk₁b, hk₁c, hd₁⟩ <;>
    rcases harc v₂ with ⟨u₂, hc₂, hp₂, hd₂⟩ | ⟨k₂, j₂, hk₂a, hk₂b, hk₂c, hd₂⟩
    · have hu : u₁ = u₂ := hfH_inj (by linarith); exact vert_ext (by rw [hc₁, hc₂, hu]) (by rw [hp₁, hp₂, hu])
    · rcases hcov k₂ j₂ (fun c => (hk₂a c).1) (fun c1 c2 => (hk₂b c1 c2).1) (fun c => (hk₂c c).1) with ⟨idx, _, hlo, hhi, hev⟩
      have habs := APPiece.abs_ge_of_absGe (hpcs_abs _ (List.getElem_mem idx.2)) ⟨j₂, hlo, hhi, hd₂.trans hev⟩
      have ha := (fH u₁).2; have hb := (fH (next u₁)).2; have : |((gVal (next v₂) : ℤ) - gVal v₂)| < (h : ℤ) := by rw [← hdiff', hd₁, abs_lt]; omega
      omega
    · rcases hcov k₁ j₁ (fun c => (hk₁a c).1) (fun c1 c2 => (hk₁b c1 c2).1) (fun c => (hk₁c c).1) with ⟨idx, _, hlo, hhi, hev⟩
      have habs := APPiece.abs_ge_of_absGe (hpcs_abs _ (List.getElem_mem idx.2)) ⟨j₁, hlo, hhi, hd₁.trans hev⟩
      have ha := (fH u₂).2; have hb := (fH (next u₂)).2; have : |((gVal (next v₁) : ℤ) - gVal v₁)| < (h : ℤ) := by rw [hdiff', hd₂, abs_lt]; omega
      omega
    · rcases hcov k₁ j₁ (fun c => (hk₁a c).1) (fun c1 c2 => (hk₁b c1 c2).1) (fun c => (hk₁c c).1) with ⟨idx₁, hkind₁, hlo₁, hhi₁, hev₁⟩
      rcases hcov k₂ j₂ (fun c => (hk₂a c).1) (fun c1 c2 => (hk₂b c1 c2).1) (fun c => (hk₂c c).1) with ⟨idx₂, hkind₂, hlo₂, hhi₂, hev₂⟩
      have hidx := pair_idx_eq_of_pairwise_separated hpcs_sep ⟨j₁, hlo₁, hhi₁, hd₁.trans hev₁⟩ ⟨j₂, hlo₂, hhi₂, hdiff'.trans (hd₂.trans hev₂)⟩
      subst hidx; have hkeq := hkind₁.symm.trans hkind₂; subst hkeq
      have hjeq := APPiece.index_eq_of_eval_eq (hpcs_inj _ (List.getElem_mem idx₁.2)) hlo₁ hhi₁ hlo₂ hhi₂
        (by simp only [Fin.getElem_fin] at hev₁ hev₂ ⊢; rw [← hev₁, ← hd₁, hdiff', hd₂, hev₂])
      subst hjeq
      by_cases c1 : k₁.1 < 5
      · have := hk₁a c1; have := hk₂a c1; exact vert_ext (by omega) (by omega)
      · by_cases c2 : k₁.1 < 10
        · have := hk₁b (by omega) c2; have := hk₂b (by omega) c2; exact vert_ext (by omega) (by omega)
        · have := hk₁c (by omega); have := hk₂c (by omega); exact vert_ext (by omega) (by omega)
  · have hi : i.1 < b := by simpa [b] using i.2
    let cidx : Fin ks'.length := ⟨(ks_H ++ List.replicate a 3).length + i.1, by simp [ks', b]; omega⟩
    have hc1 : ¬ (cidx.1 < nH) := by simp [cidx, nH]; omega
    have hc2 : ¬ (cidx.1 < nH + a) := by simp [cidx, nH]
    have hsub : cidx.1 - (nH + a) = i.1 := by simp [cidx, nH]
    exact ⟨by change gVal ⟨cidx, ⟨0, _⟩⟩ = i.1; dsimp only [gVal]; rw [dif_neg hc1, if_neg hc2, if_pos rfl, hsub],
           by change gVal ⟨cidx, ⟨1, _⟩⟩ = ks'.sum - 2 - i.1; dsimp only [gVal]; rw [dif_neg hc1, if_neg hc2, hsum', if_neg (by decide), if_pos rfl, hsub]⟩
-- ============================================================================
-- STAGE 3.4: Universal Kernel Symbolic Affine Reflection Engine (`BandSpec`)
-- Covers ALL of Regime A (Theorem M), Regime B1 (9-band), Regime B2 (6-band,
-- Pure Pauls + Bernhardsson), AND concrete small-r bases via ONE theorem!
-- ZERO double-quote characters! ZERO native_decide! Pure kernel decide!
-- ============================================================================

structure Aff3 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
deriving DecidableEq

def Aff3.eval (L : Aff3) (k m : ℤ) : ℤ := L.c0 + L.c1 * k + L.c2 * m
def aC (c : ℤ) : Aff3 := ⟨c, 0, 0⟩
def aAdd (x y : Aff3) : Aff3 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def aSub (x y : Aff3) : Aff3 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def aNeg (x : Aff3) : Aff3 := ⟨-x.c0, -x.c1, -x.c2⟩
def aSc (c : ℤ) (x : Aff3) : Aff3 := ⟨c * x.c0, c * x.c1, c * x.c2⟩

lemma Aff3.eval_aC (c k m : ℤ) : (aC c).eval k m = c := by simp [Aff3.eval, aC]
lemma Aff3.eval_aAdd (x y : Aff3) (k m : ℤ) : (aAdd x y).eval k m = x.eval k m + y.eval k m := by
  simp only [Aff3.eval, aAdd]; ring
lemma Aff3.eval_aSub (x y : Aff3) (k m : ℤ) : (aSub x y).eval k m = x.eval k m - y.eval k m := by
  simp only [Aff3.eval, aSub]; ring
lemma Aff3.eval_aNeg (x : Aff3) (k m : ℤ) : (aNeg x).eval k m = -x.eval k m := by
  simp only [Aff3.eval, aNeg]; ring
lemma Aff3.eval_aSc (c : ℤ) (x : Aff3) (k m : ℤ) : (aSc c x).eval k m = c * x.eval k m := by
  simp only [Aff3.eval, aSc]; ring

def aHalf (x : Aff3) (rem2 : ℤ) : Aff3 :=
  ⟨(x.c0 - rem2) / 2, x.c1 / 2, x.c2 / 2⟩

def aHalfValid (x : Aff3) (rem2 : ℤ) : Bool :=
  decide ((x.c0 - rem2) % 2 = 0) && decide (x.c1 % 2 = 0) && decide (x.c2 % 2 = 0)

lemma Aff3.eval_aHalf {x : Aff3} {rem2 k m : ℤ} (hv : aHalfValid x rem2 = true) :
    2 * (aHalf x rem2).eval k m + rem2 = x.eval k m := by
  simp only [aHalfValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨h0, h1⟩, h2⟩
  have h0' : 2 * ((x.c0 - rem2) / 2) + rem2 = x.c0 := by omega
  have h1' : 2 * (x.c1 / 2) = x.c1 := by omega
  have h2' : 2 * (x.c2 / 2) = x.c2 := by omega
  have h1k : 2 * (x.c1 / 2 * k) = x.c1 * k := by rw [← mul_assoc, h1']
  have h2m : 2 * (x.c2 / 2 * m) = x.c2 * m := by rw [← mul_assoc, h2']
  simp only [Aff3.eval, aHalf]
  linarith

/-- Decidable check that `L.eval k m ≥ rhs` on the entire trapezoid:
    `k ≥ kmin`, `plo * k + dlo ≤ qlo * m`, `qhi * m ≤ phi * k + dhi` (with `qlo > 0, qhi > 0`). -/
def linGeBool (L : Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  if L.c2 == 0 then
    if L.c1 == 0 then decide (rhs ≤ L.c0)
    else decide (0 ≤ L.c1) && decide (rhs ≤ L.c0 + kmin * L.c1)
  else
    let c0 := L.c0 - rhs
    if 0 ≤ L.c2 then
      let sl := L.c1 * qlo + L.c2 * plo
      decide (0 ≤ sl) && decide (0 ≤ c0 * qlo + L.c2 * dlo + kmin * sl)
    else
      let sl := L.c1 * qhi + L.c2 * phi
      decide (0 ≤ sl) && decide (0 ≤ c0 * qhi + L.c2 * dhi + kmin * sl)

lemma linGeBool_sound {L : Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : linGeBool L rhs kmin plo qlo dlo phi qhi dhi = true) :
    rhs ≤ L.eval k m := by
  simp only [linGeBool] at hb
  split_ifs at hb with hc20 hc10 hc2
  · have h2 : L.c2 = 0 := beq_iff_eq.mp hc20
    have h1 : L.c1 = 0 := beq_iff_eq.mp hc10
    simp only [Aff3.eval, h1, h2, zero_mul, add_zero]; exact of_decide_eq_true hb
  · have h2 : L.c2 = 0 := beq_iff_eq.mp hc20
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hmul : kmin * L.c1 ≤ k * L.c1 := Int.mul_le_mul_of_nonneg_right hk hb.1
    simp only [Aff3.eval, h2, zero_mul, add_zero]; linarith [hb.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨hsl, h0⟩
    have h1 : 0 ≤ (L.eval k m - rhs) * qlo := by
      have hmul : L.c2 * (plo * k + dlo) ≤ L.c2 * (qlo * m) :=
        Int.mul_le_mul_of_nonneg_left hlo hc2
      have hksl : kmin * (L.c1 * qlo + L.c2 * plo) ≤ k * (L.c1 * qlo + L.c2 * plo) :=
        Int.mul_le_mul_of_nonneg_right hk hsl
      have hid : (L.eval k m - rhs) * qlo =
          (L.c0 - rhs) * qlo + k * (L.c1 * qlo + L.c2 * plo) + (L.c2 * (qlo * m) - L.c2 * (plo * k)) := by
        simp only [Aff3.eval]; ring
      linarith
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨hsl, h0⟩
    have hc2_neg : 0 ≤ -L.c2 := by omega
    have h1 : 0 ≤ (L.eval k m - rhs) * qhi := by
      have hmul : (-L.c2) * (qhi * m) ≤ (-L.c2) * (phi * k + dhi) :=
        Int.mul_le_mul_of_nonneg_left hhi hc2_neg
      have hksl : kmin * (L.c1 * qhi + L.c2 * phi) ≤ k * (L.c1 * qhi + L.c2 * phi) :=
        Int.mul_le_mul_of_nonneg_right hk hsl
      have hid : (L.eval k m - rhs) * qhi =
          (L.c0 - rhs) * qhi + k * (L.c1 * qhi + L.c2 * phi) + ((-L.c2) * (phi * k) - (-L.c2) * (qhi * m)) := by
        simp only [Aff3.eval]; ring
      linarith
    nlinarith

def linSubGeBool (A B : Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  let c2 := A.c2 - B.c2
  if c2 == 0 then
    let c1 := A.c1 - B.c1
    if c1 == 0 then decide (rhs ≤ A.c0 - B.c0)
    else decide (0 ≤ c1) && decide (rhs ≤ A.c0 - B.c0 + kmin * c1)
  else
    let c0 := A.c0 - B.c0 - rhs
    if 0 ≤ c2 then
      let sl := (A.c1 - B.c1) * qlo + c2 * plo
      decide (0 ≤ sl) && decide (0 ≤ c0 * qlo + c2 * dlo + kmin * sl)
    else
      let sl := (A.c1 - B.c1) * qhi + c2 * phi
      decide (0 ≤ sl) && decide (0 ≤ c0 * qhi + c2 * dhi + kmin * sl)

lemma linSubGeBool_sound {A B : Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : linSubGeBool A B rhs kmin plo qlo dlo phi qhi dhi = true) :
    rhs ≤ A.eval k m - B.eval k m := by
  have h := linGeBool_sound hqlo hqhi hk hlo hhi (L := aSub A B) hb
  rwa [Aff3.eval_aSub] at h

def linLeBool (L : Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  linGeBool (aNeg L) (-rhs) kmin plo qlo dlo phi qhi dhi

lemma linLeBool_sound {L : Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : linLeBool L rhs kmin plo qlo dlo phi qhi dhi = true) :
    L.eval k m ≤ rhs := by
  have h := linGeBool_sound hqlo hqhi hk hlo hhi hb
  rw [Aff3.eval_aNeg] at h; omega

/-- Symbolic affine piece `j ↦ sl * j + off` on `j ∈ [lo, hi)`. -/
structure SymPiece where
  lo : Aff3
  hi : Aff3
  sl : ℤ
  off : Aff3
deriving DecidableEq

def SymPiece.toAP (sp : SymPiece) (k m : ℤ) : APPiece :=
  ⟨(sp.lo.eval k m).toNat, (sp.hi.eval k m).toNat, sp.sl, sp.off.eval k m⟩

def SymPiece.minAff (sp : SymPiece) : Aff3 :=
  if 0 ≤ sp.sl then aAdd (aSc sp.sl sp.lo) sp.off
  else aAdd (aSc sp.sl (aSub sp.hi (aC 1))) sp.off

def SymPiece.maxAff (sp : SymPiece) : Aff3 :=
  if 0 ≤ sp.sl then aAdd (aSc sp.sl (aSub sp.hi (aC 1))) sp.off
  else aAdd (aSc sp.sl sp.lo) sp.off

lemma SymPiece.toAP_min_max {sp : SymPiece} {k m : ℤ}
    (hlo0 : 0 ≤ sp.lo.eval k m) (hdiff : 1 ≤ sp.hi.eval k m - sp.lo.eval k m) :
    (sp.toAP k m).minVal = sp.minAff.eval k m ∧
    (sp.toAP k m).maxVal = sp.maxAff.eval k m := by
  have hloN : ((sp.lo.eval k m).toNat : ℤ) = sp.lo.eval k m := Int.toNat_of_nonneg hlo0
  have hhi0 : 0 ≤ sp.hi.eval k m := by omega
  have hhiN : ((sp.hi.eval k m).toNat : ℤ) = sp.hi.eval k m := Int.toNat_of_nonneg hhi0
  simp only [SymPiece.toAP, APPiece.minVal, APPiece.maxVal, SymPiece.minAff, SymPiece.maxAff, hloN, hhiN]
  split_ifs with hsl <;>
    simp only [Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aSub, Aff3.eval_aC, and_self]

/-- Normalize singleton pieces (`hi - lo = 1`, i.e., `minAff = maxAff`) to `sl = 0, off = minAff`
    so mod-2 / mod-3 separation works on singleton pieces too (matching `sym_ap_lib.py`!). -/
def SymPiece.normSingleton (sp : SymPiece) : SymPiece :=
  if sp.minAff == sp.maxAff then ⟨sp.lo, sp.hi, 0, sp.minAff⟩ else sp

lemma SymPiece.normSingleton_eval {sp : SymPiece} {k m : ℤ} {j : ℕ}
    (hlo0 : 0 ≤ sp.lo.eval k m) (hdiff : 1 ≤ sp.hi.eval k m - sp.lo.eval k m)
    (hlo : (sp.lo.eval k m).toNat ≤ j) (hhi : j < (sp.hi.eval k m).toNat) :
    sp.sl * (j : ℤ) + sp.off.eval k m =
      sp.normSingleton.sl * (j : ℤ) + sp.normSingleton.off.eval k m ∧
    sp.normSingleton.lo = sp.lo ∧ sp.normSingleton.hi = sp.hi := by
  simp only [SymPiece.normSingleton]
  split_ifs with hEq
  · have hEq' : sp.minAff = sp.maxAff := beq_iff_eq.mp hEq
    have hmn := SymPiece.toAP_min_max hlo0 hdiff
    have hloN : ((sp.lo.eval k m).toNat : ℤ) = sp.lo.eval k m := Int.toNat_of_nonneg hlo0
    have hhiN : ((sp.hi.eval k m).toNat : ℤ) = sp.hi.eval k m := Int.toNat_of_nonneg (by omega)
    have hj_ge : sp.lo.eval k m ≤ (j : ℤ) := by omega
    have hj_le : (j : ℤ) ≤ sp.hi.eval k m - 1 := by omega
    have hmeq : (sp.toAP k m).minVal = (sp.toAP k m).maxVal := by rw [hmn.1, hmn.2, hEq']
    simp only [SymPiece.toAP, APPiece.minVal, APPiece.maxVal, hloN, hhiN] at hmeq
    have hval : sp.sl * (j : ℤ) + sp.off.eval k m = (sp.toAP k m).minVal := by
      simp only [SymPiece.toAP, APPiece.minVal, hloN, hhiN]
      split_ifs at hmeq ⊢ with hsl
      · by_cases hsz : sp.sl = 0
        · rw [hsz]; simp
        · have hlh : sp.lo.eval k m = sp.hi.eval k m - 1 := by
            have h0 : sp.sl * (sp.lo.eval k m - (sp.hi.eval k m - 1)) = 0 := by linarith
            rcases mul_eq_zero.mp h0 with h | h <;> omega
          have hjeq : (j : ℤ) = sp.lo.eval k m := by omega
          rw [hjeq]
      · have hlh : sp.lo.eval k m = sp.hi.eval k m - 1 := by
          have h0 : sp.sl * (sp.lo.eval k m - (sp.hi.eval k m - 1)) = 0 := by linarith
          rcases mul_eq_zero.mp h0 with h | h <;> omega
        have hjeq : (j : ℤ) = sp.hi.eval k m - 1 := by omega
        rw [hjeq]
    refine ⟨?_, rfl, rfl⟩
    simp only [zero_mul, zero_add]
    rw [hval, hmn.1]
  · exact ⟨rfl, rfl, rfl⟩

/-- Check a single piece is non-empty (`0 ≤ lo`, `1 ≤ hi - lo`), injective (`sl ≠ 0 ∨ hi - lo = 1`),
    and has `|d| ≥ h` and `d ≠ 0` on the trapezoid. -/
def checkPieceBool (sp : SymPiece) (hAff : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  let spn := sp.normSingleton
  let mn := spn.minAff
  let mx := spn.maxAff
  linGeBool sp.lo 0 kmin plo qlo dlo phi qhi dhi &&
  linGeBool (aSub sp.hi sp.lo) 1 kmin plo qlo dlo phi qhi dhi &&
  (decide (spn.sl ≠ 0) || linLeBool (aSub sp.hi sp.lo) 1 kmin plo qlo dlo phi qhi dhi) &&
  ((linGeBool (aSub mn hAff) 0 kmin plo qlo dlo phi qhi dhi &&
    linGeBool mn 1 kmin plo qlo dlo phi qhi dhi) ||
   (linLeBool (aAdd mx hAff) 0 kmin plo qlo dlo phi qhi dhi &&
    linLeBool mx (-1) kmin plo qlo dlo phi qhi dhi))

structure PrePiece where
  sl : ℤ
  off : Aff3
  mn : Aff3
  mx : Aff3

def mkPrePiece (sp : SymPiece) : PrePiece :=
  let p := sp.normSingleton
  ⟨p.sl, p.off, p.minAff, p.maxAff⟩

def checkPairSepPreRest (p1 p2 : PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  linSubGeBool p1.mn p2.mx 1 kmin plo qlo dlo phi qhi dhi ||
  (decide (p1.sl % 2 = 0) && decide (p2.sl % 2 = 0) &&
   decide ((p1.off.c1 - p2.off.c1) % 2 = 0) && decide ((p1.off.c2 - p2.off.c2) % 2 = 0) &&
   decide ((p1.off.c0 - p2.off.c0) % 2 ≠ 0)) ||
  (decide (p1.sl % 3 = 0) && decide (p2.sl % 3 = 0) &&
   decide ((p1.off.c1 - p2.off.c1) % 3 = 0) && decide ((p1.off.c2 - p2.off.c2) % 3 = 0) &&
   decide ((p1.off.c0 - p2.off.c0) % 3 ≠ 0))

def checkPairSepPre (p1 p2 : PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  linSubGeBool p2.mn p1.mx 1 kmin plo qlo dlo phi qhi dhi ||
  checkPairSepPreRest p1 p2 kmin plo qlo dlo phi qhi dhi

def checkPairSepBool (sp1 sp2 : SymPiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  checkPairSepPre (mkPrePiece sp1) (mkPrePiece sp2) kmin plo qlo dlo phi qhi dhi

def checkAllPairSepPre (pcs : List PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  match pcs with
  | [] => true
  | p :: rest =>
    rest.all (fun q => checkPairSepPre p q kmin plo qlo dlo phi qhi dhi) &&
    checkAllPairSepPre rest kmin plo qlo dlo phi qhi dhi

def insSortK (x : ℤ × PrePiece) : List (ℤ × PrePiece) → List (ℤ × PrePiece)
  | [] => [x]
  | y :: ys => if decide (x.1 ≤ y.1) then x :: y :: ys else y :: insSortK x ys

def sortPreK : List (ℤ × PrePiece) → List (ℤ × PrePiece)
  | [] => []
  | x :: xs => insSortK x (sortPreK xs)

def sortPre (k0 m0 : ℤ) (xs : List PrePiece) : List PrePiece :=
  (sortPreK (xs.map fun p => (p.mn.eval k0 m0, p))).map Prod.snd

def isMonoMn (kmin plo qlo dlo phi qhi dhi : ℤ) : List PrePiece → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => linSubGeBool q.mn p.mn 0 kmin plo qlo dlo phi qhi dhi && isMonoMn kmin plo qlo dlo phi qhi dhi (q :: rest)

def sweepOne (p : PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : List PrePiece → Bool
  | [] => true
  | q :: rest =>
    if linSubGeBool q.mn p.mx 1 kmin plo qlo dlo phi qhi dhi then true
    else checkPairSepPreRest p q kmin plo qlo dlo phi qhi dhi && sweepOne p kmin plo qlo dlo phi qhi dhi rest

def sweepAll (kmin plo qlo dlo phi qhi dhi : ℤ) : List PrePiece → Bool
  | [] => true
  | p :: rest => sweepOne p kmin plo qlo dlo phi qhi dhi rest && sweepAll kmin plo qlo dlo phi qhi dhi rest

def checkAllPairSepFast (pcs : List PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  let sp := sortPre kmin ((plo * kmin + dlo + qlo - 1) / qlo) pcs
  if isMonoMn kmin plo qlo dlo phi qhi dhi sp then sweepAll kmin plo qlo dlo phi qhi dhi sp
  else checkAllPairSepPre pcs kmin plo qlo dlo phi qhi dhi

def checkTrapezoidBool (pcs : List SymPiece) (hAff : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  pcs.all (fun p => checkPieceBool p hAff kmin plo qlo dlo phi qhi dhi) &&
  checkAllPairSepFast (pcs.map mkPrePiece) kmin plo qlo dlo phi qhi dhi

lemma checkPieceBool_sound {sp : SymPiece} {hAff : Aff3} {kmin plo qlo dlo phi qhi dhi k m : ℤ} {h : ℕ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hh : hAff.eval k m = (h : ℤ))
    (hb : checkPieceBool sp hAff kmin plo qlo dlo phi qhi dhi = true) :
    0 ≤ sp.lo.eval k m ∧
    1 ≤ sp.hi.eval k m - sp.lo.eval k m ∧
    (sp.normSingleton.toAP k m).injectiveOn ∧
    (sp.normSingleton.toAP k m).absGe h := by
  simp only [checkPieceBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨hb_lo, hb_hi⟩, hb_inj⟩, hb_abs⟩
  have hlo0 : 0 ≤ sp.lo.eval k m := linGeBool_sound hqlo hqhi hk hlo hhi hb_lo
  have hdiff : 1 ≤ sp.hi.eval k m - sp.lo.eval k m := by
    have := linGeBool_sound hqlo hqhi hk hlo hhi hb_hi
    rwa [Aff3.eval_aSub] at this
  have hloN_eq : sp.normSingleton.lo = sp.lo := by
    simp only [SymPiece.normSingleton]; split_ifs <;> rfl
  have hhiN_eq : sp.normSingleton.hi = sp.hi := by
    simp only [SymPiece.normSingleton]; split_ifs <;> rfl
  have hlo0' : 0 ≤ sp.normSingleton.lo.eval k m := by rw [hloN_eq]; exact hlo0
  have hdiff' : 1 ≤ sp.normSingleton.hi.eval k m - sp.normSingleton.lo.eval k m := by
    rw [hloN_eq, hhiN_eq]; exact hdiff
  have hmn := SymPiece.toAP_min_max hlo0' hdiff'
  refine ⟨hlo0, hdiff, ?_, ?_⟩
  · rcases hb_inj with hsl | hle1
    · left; exact hsl
    · right
      have h1 := linLeBool_sound hqlo hqhi hk hlo hhi hle1
      rw [Aff3.eval_aSub] at h1
      simp only [SymPiece.toAP, hloN_eq, hhiN_eq]
      omega
  · rcases hb_abs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have ha := linGeBool_sound hqlo hqhi hk hlo hhi h1
      have hb' := linGeBool_sound hqlo hqhi hk hlo hhi h2
      rw [Aff3.eval_aSub, hh] at ha
      rw [hmn.1]; omega
    · right
      have ha := linLeBool_sound hqlo hqhi hk hlo hhi h1
      have hb' := linLeBool_sound hqlo hqhi hk hlo hhi h2
      rw [Aff3.eval_aAdd, hh] at ha
      rw [hmn.2]; omega

private def preSep (k m : ℤ) (p1 p2 : PrePiece) : Prop :=
  p1.mx.eval k m < p2.mn.eval k m ∨ p2.mx.eval k m < p1.mn.eval k m ∨
  (2 ∣ p1.sl ∧ 2 ∣ p2.sl ∧ p1.off.eval k m % 2 ≠ p2.off.eval k m % 2) ∨
  (3 ∣ p1.sl ∧ 3 ∣ p2.sl ∧ p1.off.eval k m % 3 ≠ p2.off.eval k m % 3)

private lemma preSep_symm {k m : ℤ} {p1 p2 : PrePiece} (h : preSep k m p1 p2) : preSep k m p2 p1 := by
  rcases h with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm⟩))

private lemma mod_sep_pre {p1 p2 : PrePiece} {k m d : ℤ}
    (hs1 : p1.sl % d = 0) (hs2 : p2.sl % d = 0)
    (hc1 : (p1.off.c1 - p2.off.c1) % d = 0) (hc2 : (p1.off.c2 - p2.off.c2) % d = 0)
    (hc0 : (p1.off.c0 - p2.off.c0) % d ≠ 0) :
    d ∣ p1.sl ∧ d ∣ p2.sl ∧ p1.off.eval k m % d ≠ p2.off.eval k m % d := by
  simp only [Aff3.eval]
  refine ⟨Int.dvd_of_emod_eq_zero hs1, Int.dvd_of_emod_eq_zero hs2, fun hmeq => ?_⟩
  rcases Int.dvd_of_emod_eq_zero hc1 with ⟨q1, hq1⟩
  rcases Int.dvd_of_emod_eq_zero hc2 with ⟨q2, hq2⟩
  have hsub : (p1.off.c0 + p1.off.c1 * k + p1.off.c2 * m) - (p2.off.c0 + p2.off.c1 * k + p2.off.c2 * m) =
      (p1.off.c0 - p2.off.c0) + d * (q1 * k + q2 * m) := by linear_combination k * hq1 + m * hq2
  have hd0 : ((p1.off.c0 + p1.off.c1 * k + p1.off.c2 * m) - (p2.off.c0 + p2.off.c1 * k + p2.off.c2 * m)) % d = 0 := by
    rw [Int.sub_emod, hmeq, sub_self, Int.zero_emod]
  rw [hsub, Int.add_mul_emod_self_left] at hd0; exact hc0 hd0

private lemma checkPairSepPreRest_sound {p1 p2 : PrePiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : checkPairSepPreRest p1 p2 kmin plo qlo dlo phi qhi dhi = true) :
    preSep k m p1 p2 := by
  dsimp only [checkPairSepPreRest] at hb
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hb
  rcases hb with (h21 | ⟨⟨⟨⟨hs1, hs2⟩, hc1⟩, hc2⟩, hc0⟩) | ⟨⟨⟨⟨hs1, hs2⟩, hc1⟩, hc2⟩, hc0⟩
  · right; left
    have h := linSubGeBool_sound hqlo hqhi hk hlo hhi h21; omega
  · right; right; left; exact mod_sep_pre (of_decide_eq_true hs1) (of_decide_eq_true hs2) (of_decide_eq_true hc1) (of_decide_eq_true hc2) (of_decide_eq_true hc0)
  · right; right; right; exact mod_sep_pre (of_decide_eq_true hs1) (of_decide_eq_true hs2) (of_decide_eq_true hc1) (of_decide_eq_true hc2) (of_decide_eq_true hc0)

private lemma checkPairSepPre_sound {p1 p2 : PrePiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : checkPairSepPre p1 p2 kmin plo qlo dlo phi qhi dhi = true) :
    preSep k m p1 p2 := by
  simp only [checkPairSepPre, Bool.or_eq_true] at hb
  rcases hb with h12 | hrest
  · left; have h := linSubGeBool_sound hqlo hqhi hk hlo hhi h12; omega
  · exact checkPairSepPreRest_sound hqlo hqhi hk hlo hhi hrest

lemma checkPairSepBool_sound {sp1 sp2 : SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (h1lo : 0 ≤ sp1.lo.eval k m) (h1d : 1 ≤ sp1.hi.eval k m - sp1.lo.eval k m)
    (h2lo : 0 ≤ sp2.lo.eval k m) (h2d : 1 ≤ sp2.hi.eval k m - sp2.lo.eval k m)
    (hb : checkPairSepBool sp1 sp2 kmin plo qlo dlo phi qhi dhi = true) :
    APPiece.separated (sp1.normSingleton.toAP k m) (sp2.normSingleton.toAP k m) := by
  have hps := checkPairSepPre_sound hqlo hqhi hk hlo hhi hb
  have hlo1' : 0 ≤ sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h1lo
  have hd1' : 1 ≤ sp1.normSingleton.hi.eval k m - sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h1d
  have hlo2' : 0 ≤ sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h2lo
  have hd2' : 1 ≤ sp2.normSingleton.hi.eval k m - sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h2d
  have hmn1 := SymPiece.toAP_min_max hlo1' hd1'
  have hmn2 := SymPiece.toAP_min_max hlo2' hd2'
  dsimp only [preSep, mkPrePiece] at hps
  dsimp only [APPiece.separated]
  rw [hmn1.1, hmn1.2, hmn2.1, hmn2.2]; exact hps

private lemma insSortK_perm (x : ℤ × PrePiece) (xs : List (ℤ × PrePiece)) :
    (insSortK x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp only [insSortK]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma sortPreK_perm (xs : List (ℤ × PrePiece)) : (sortPreK xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insSortK_perm x _).trans (ih.cons x)

private lemma sortPre_perm (k0 m0 : ℤ) (xs : List PrePiece) :
    (sortPre k0 m0 xs).Perm xs := by
  simpa [sortPre, List.map_map, Function.comp_def] using (sortPreK_perm (xs.map fun p => (p.mn.eval k0 m0, p))).map Prod.snd

private lemma isMonoMn_tail {kmin plo qlo dlo phi qhi dhi : ℤ} {p : PrePiece} {rest : List PrePiece}
    (hm : isMonoMn kmin plo qlo dlo phi qhi dhi (p :: rest) = true) :
    isMonoMn kmin plo qlo dlo phi qhi dhi rest = true := by
  cases rest with
  | nil => rfl
  | cons q tl => simp only [isMonoMn, Bool.and_eq_true] at hm; exact hm.2

private lemma isMonoMn_head {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi) :
    ∀ {p : PrePiece} {rest : List PrePiece},
    isMonoMn kmin plo qlo dlo phi qhi dhi (p :: rest) = true →
    ∀ q ∈ rest, p.mn.eval k m ≤ q.mn.eval k m := by
  intro p rest
  induction rest generalizing p with
  | nil => intro _ q hq; simp at hq
  | cons r tl ih =>
    intro hm q hq
    simp only [isMonoMn, Bool.and_eq_true] at hm
    have hpr : p.mn.eval k m ≤ r.mn.eval k m := by
      have h := linSubGeBool_sound hqlo hqhi hk hlo hhi hm.1; omega
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hpr
    · exact le_trans hpr (ih hm.2 q htl)

private lemma sweepOne_sound {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    {p : PrePiece} : ∀ {rest : List PrePiece},
    isMonoMn kmin plo qlo dlo phi qhi dhi rest = true →
    sweepOne p kmin plo qlo dlo phi qhi dhi rest = true →
    ∀ q ∈ rest, preSep k m p q := by
  intro rest
  induction rest with
  | nil => intro _ _ q hq; simp at hq
  | cons r tl ih =>
    intro hm hs q hq
    simp only [sweepOne] at hs
    split_ifs at hs with hcut
    · have hpr : p.mx.eval k m < r.mn.eval k m := by
        have h := linSubGeBool_sound hqlo hqhi hk hlo hhi hcut; omega
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inl hpr
      · exact Or.inl (lt_of_lt_of_le hpr (isMonoMn_head hqlo hqhi hk hlo hhi hm q htl))
    · simp only [Bool.and_eq_true] at hs
      rcases List.mem_cons.mp hq with rfl | htl
      · exact checkPairSepPreRest_sound hqlo hqhi hk hlo hhi hs.1
      · exact ih (isMonoMn_tail hm) hs.2 q htl

private lemma sweepAll_sound {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi) :
    ∀ {pcs : List PrePiece},
    isMonoMn kmin plo qlo dlo phi qhi dhi pcs = true →
    sweepAll kmin plo qlo dlo phi qhi dhi pcs = true →
    pcs.Pairwise (preSep k m) := by
  intro pcs
  induction pcs with
  | nil => intro _ _; simp
  | cons p rest ih =>
    intro hm hs
    simp only [sweepAll, Bool.and_eq_true] at hs
    have hmt := isMonoMn_tail hm
    exact List.pairwise_cons.mpr ⟨sweepOne_sound hqlo hqhi hk hlo hhi hmt hs.1, ih hmt hs.2⟩

private lemma checkAllPairSepPre_sound {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi) :
    ∀ {pcs : List PrePiece},
    checkAllPairSepPre pcs kmin plo qlo dlo phi qhi dhi = true →
    pcs.Pairwise (preSep k m) := by
  intro pcs
  induction pcs with
  | nil => intro _; simp
  | cons p rest ih =>
    intro hs
    simp only [checkAllPairSepPre, Bool.and_eq_true, List.all_eq_true] at hs
    exact List.pairwise_cons.mpr ⟨fun q hq => checkPairSepPre_sound hqlo hqhi hk hlo hhi (hs.1 q hq), ih hs.2⟩

lemma checkAllPairSepFast_sound_sym {pcs : List SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hbnds : ∀ sp ∈ pcs, 0 ≤ sp.lo.eval k m ∧ 1 ≤ sp.hi.eval k m - sp.lo.eval k m)
    (hsep : checkAllPairSepFast (pcs.map mkPrePiece) kmin plo qlo dlo phi qhi dhi = true) :
    (pcs.map (fun sp => sp.normSingleton.toAP k m)).Pairwise APPiece.separated := by
  have hpw_pre : (pcs.map mkPrePiece).Pairwise (preSep k m) := by
    simp only [checkAllPairSepFast] at hsep
    split_ifs at hsep with hmono
    · exact ((sortPre_perm _ _ _).pairwise_iff (fun h => preSep_symm h)).mp (sweepAll_sound hqlo hqhi hk hlo hhi hmono hsep)
    · exact checkAllPairSepPre_sound hqlo hqhi hk hlo hhi hsep
  rw [List.pairwise_map] at hpw_pre ⊢
  refine List.Pairwise.imp_of_mem ?_ hpw_pre
  intro sp1 sp2 hm1 hm2 hps
  have hb1 := hbnds sp1 hm1; have hb2 := hbnds sp2 hm2
  have hlo1' : 0 ≤ sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb1.1
  have hd1' : 1 ≤ sp1.normSingleton.hi.eval k m - sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb1.2
  have hlo2' : 0 ≤ sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb2.1
  have hd2' : 1 ≤ sp2.normSingleton.hi.eval k m - sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb2.2
  have hmn1 := SymPiece.toAP_min_max hlo1' hd1'
  have hmn2 := SymPiece.toAP_min_max hlo2' hd2'
  dsimp only [preSep, mkPrePiece] at hps
  dsimp only [APPiece.separated]
  rw [hmn1.1, hmn1.2, hmn2.1, hmn2.2]
  exact hps

/-- Coverage predicate for a list of `SymPiece` on `f : ℕ → ℤ` over `j < p`. -/
def SymCov (pcs : List SymPiece) (k m : ℤ) (p : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ j < p, ∃ sp ∈ pcs,
    0 ≤ sp.lo.eval k m ∧
    (sp.lo.eval k m).toNat ≤ j ∧ j < (sp.hi.eval k m).toNat ∧
    f j = sp.sl * (j : ℤ) + sp.off.eval k m

/-- Symbolic affine decomposition of `queensRawBase p` given `p % 6 = r6`, `p % 12 = r12`. -/
def symQueensRawAff (p : Aff3) (r6 r12 : ℕ) : Option (List SymPiece) :=
  if r6 = 2 then
    if aHalfValid p 0 then
      let m := aHalf p 0
      let rem : ℤ := (((r12 / 2) % 2 : ℕ) : ℤ)
      if aHalfValid m rem then
        let c := aAdd (aHalf m rem) (aC 1)
        some [
          ⟨aC 0, c, 2, aSub m (aC 1)⟩,
          ⟨c, m, 2, aSub (aNeg m) (aC 1)⟩,
          ⟨m, aSub p c, 2, aAdd (aNeg m) (aC 2)⟩,
          ⟨aSub p c, p, 2, aAdd (aSc (-3) m) (aC 2)⟩
        ]
      else none
    else none
  else if r6 = 3 then
    let pm1 := aSub p (aC 1)
    if aHalfValid pm1 0 then
      let m := aHalf pm1 0
      let r12' := (r12 + 11) % 12
      let rem : ℤ := (((r12' / 2) % 2 : ℕ) : ℤ)
      if aHalfValid m rem then
        let c := aAdd (aHalf m rem) (aC 1)
        some [
          ⟨aC 0, c, 2, aSub m (aC 1)⟩,
          ⟨c, m, 2, aSub (aNeg m) (aC 1)⟩,
          ⟨m, aSub pm1 c, 2, aAdd (aNeg m) (aC 2)⟩,
          ⟨aSub pm1 c, pm1, 2, aAdd (aSc (-3) m) (aC 2)⟩,
          ⟨pm1, p, 0, pm1⟩
        ]
      else none
    else none
  else
    let rem := ((r6 % 2 : ℕ) : ℤ)
    if aHalfValid p rem then
      let h := aHalf p rem
      some [
        ⟨aC 0, h, 2, aC 1⟩,
        ⟨h, p, 2, aSc (-2) h⟩
      ]
    else none

private lemma symBernEven_cov {pAff : Aff3} {r12 : ℕ} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = 2) (hr12 : p % 12 = r12) (h8 : 8 ≤ p)
    (hv1 : aHalfValid pAff 0 = true)
    (hv2 : aHalfValid (aHalf pAff 0) (((r12 / 2) % 2 : ℕ) : ℤ) = true) :
    let mA := aHalf pAff 0
    let cA := aAdd (aHalf mA (((r12 / 2) % 2 : ℕ) : ℤ)) (aC 1)
    SymCov [⟨aC 0, cA, 2, aSub mA (aC 1)⟩,
            ⟨cA, mA, 2, aSub (aNeg mA) (aC 1)⟩,
            ⟨mA, aSub pAff cA, 2, aAdd (aNeg mA) (aC 2)⟩,
            ⟨aSub pAff cA, pAff, 2, aAdd (aSc (-3) mA) (aC 2)⟩]
      k m p (fun j => (bernEvenRaw p j : ℤ)) := by
  intro mA cA j hj
  have hmE := Aff3.eval_aHalf (k := k) (m := m) hv1
  have hcE := Aff3.eval_aHalf (k := k) (m := m) hv2
  have hm_eq : mA.eval k m = ((p / 2 : ℕ) : ℤ) := by dsimp only [mA]; omega
  have hremN : (r12 / 2) % 2 = (p / 2) % 2 := by omega
  have hcE' : 2 * (aHalf mA (((r12 / 2) % 2 : ℕ) : ℤ)).eval k m + (((r12 / 2) % 2 : ℕ) : ℤ) = ((p / 2 : ℕ) : ℤ) := by
    rw [← hm_eq]; exact hcE
  have hc_eq : cA.eval k m = (((p / 2) / 2 + 1 : ℕ) : ℤ) := by
    dsimp only [cA]; rw [Aff3.eval_aAdd, Aff3.eval_aC]
    have hrem : (((r12 / 2) % 2 : ℕ) : ℤ) = (((p / 2) % 2 : ℕ) : ℤ) := by exact_mod_cast hremN
    omega
  by_cases h1 : j < p / 2 / 2 + 1
  · refine ⟨⟨aC 0, cA, 2, aSub mA (aC 1)⟩, by simp, by simp [Aff3.eval_aC], ?_, ?_, ?_⟩
    · simp [Aff3.eval_aC]
    · rw [hc_eq]; omega
    · simp only [bernEvenRaw, if_pos h1, Aff3.eval_aSub, Aff3.eval_aC, hm_eq]; omega
  · by_cases h2 : j < p / 2
    · refine ⟨⟨cA, mA, 2, aSub (aNeg mA) (aC 1)⟩, by simp, by dsimp only; omega, ?_, ?_, ?_⟩
      · rw [hc_eq]; omega
      · rw [hm_eq]; omega
      · simp only [bernEvenRaw, if_neg h1, if_pos h2, Aff3.eval_aSub, Aff3.eval_aNeg, Aff3.eval_aC, hm_eq]; omega
    · by_cases h3 : j < p - (p / 2 / 2 + 1)
      · refine ⟨⟨mA, aSub pAff cA, 2, aAdd (aNeg mA) (aC 2)⟩, by simp, by dsimp only; omega, ?_, ?_, ?_⟩
        · rw [hm_eq]; omega
        · rw [Aff3.eval_aSub, hp, hc_eq]; omega
        · simp only [bernEvenRaw, if_neg h1, if_neg h2, if_pos h3, Aff3.eval_aAdd, Aff3.eval_aNeg, Aff3.eval_aC, hm_eq]; omega
      · refine ⟨⟨aSub pAff cA, pAff, 2, aAdd (aSc (-3) mA) (aC 2)⟩, by simp, ?_, ?_, ?_, ?_⟩
        · rw [Aff3.eval_aSub, hp, hc_eq]; omega
        · rw [Aff3.eval_aSub, hp, hc_eq]; omega
        · rw [hp]; omega
        · simp only [bernEvenRaw, if_neg h1, if_neg h2, if_neg h3, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hm_eq]; omega

lemma symQueensRawAff_cov {pAff : Aff3} {r6 r12 : ℕ} {pcs : List SymPiece} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = r6) (hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hopt : symQueensRawAff pAff r6 r12 = some pcs) :
    SymCov pcs k m p (fun j => (queensRawBase p j : ℤ)) := by
  simp only [symQueensRawAff] at hopt
  split_ifs at hopt with h2 hv1 hv2 h3 hv3 hv4 hvp
  · cases hopt
    intro j hj
    have hq : queensRawBase p j = bernEvenRaw p j := by simp [queensRawBase, hr6, h2]
    rcases symBernEven_cov hp (by omega) (hr12 (Or.inl (by omega))) (hp2 (by omega)) hv1 hv2 j hj with ⟨sp, hm, h0, hlo, hhi, hev⟩
    exact ⟨sp, hm, h0, hlo, hhi, by dsimp only; rw [hq]; exact hev⟩
  · cases hopt
    intro j hj
    have hq : queensRawBase p j = bernOddRaw p j := by simp [queensRawBase, hr6, h3]
    have h9 : 9 ≤ p := hp3 (by omega)
    have hr12_3 : p % 12 = r12 := hr12 (Or.inr (by omega))
    by_cases hlt : j < p - 1
    · have hpm1 : (aSub pAff (aC 1)).eval k m = ((p - 1 : ℕ) : ℤ) := by
        rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
      have hr6' : (p - 1) % 6 = 2 := by omega
      have hr12' : (p - 1) % 12 = (r12 + 11) % 12 := by omega
      rcases symBernEven_cov hpm1 hr6' hr12' (by omega) hv3 hv4 j hlt with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      refine ⟨sp, ?_, h0, hlo, hhi, by dsimp only; rw [hq, bernOddRaw, if_pos hlt]; exact hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨⟨aSub pAff (aC 1), pAff, 0, aSub pAff (aC 1)⟩, by simp, ?_, ?_, ?_, ?_⟩
      · rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
      · rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
      · rw [hp]; omega
      · dsimp only; rw [hq, bernOddRaw, if_neg hlt, Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
  · cases hopt
    intro j hj
    have hq : queensRawBase p j = paulsRaw p j := by simp [queensRawBase, hr6, h2, h3]
    have hhE := Aff3.eval_aHalf (k := k) (m := m) hvp
    have hh_eq : (aHalf pAff ((r6 % 2 : ℕ) : ℤ)).eval k m = ((p / 2 : ℕ) : ℤ) := by omega
    by_cases hlt : j < p / 2
    · refine ⟨⟨aC 0, aHalf pAff ((r6 % 2 : ℕ) : ℤ), 2, aC 1⟩, by simp, by simp [Aff3.eval_aC], ?_, ?_, ?_⟩
      · simp [Aff3.eval_aC]
      · rw [hh_eq]; omega
      · dsimp only; rw [hq, paulsRaw, if_pos hlt, Aff3.eval_aC]; omega
    · refine ⟨⟨aHalf pAff ((r6 % 2 : ℕ) : ℤ), pAff, 2, aSc (-2) (aHalf pAff ((r6 % 2 : ℕ) : ℤ))⟩, by simp, ?_, ?_, ?_, ?_⟩
      · rw [hh_eq]; omega
      · rw [hh_eq]; omega
      · rw [hp]; omega
      · dsimp only; rw [hq, paulsRaw, if_neg hlt, Aff3.eval_aSc, hh_eq]; omega

def symQueensAff (p : Aff3) (r6 r12 : ℕ) (s : Fin 4) : Option (List SymPiece) :=
  match symQueensRawAff p r6 r12 with
  | none => none
  | some raw =>
    let pm1 := aSub p (aC 1)
    match s.1 with
    | 0 => some raw
    | 1 => some (raw.map fun sp => ⟨sp.lo, sp.hi, -sp.sl, aSub pm1 sp.off⟩)
    | 2 => some (raw.reverse.map fun sp => ⟨aSub p sp.hi, aSub p sp.lo, -sp.sl, aAdd (aSc sp.sl pm1) sp.off⟩)
    | _ => some (raw.reverse.map fun sp => ⟨aSub p sp.hi, aSub p sp.lo, sp.sl, aSub pm1 (aAdd (aSc sp.sl pm1) sp.off)⟩)

lemma symQueensAff_cov {pAff : Aff3} {r6 r12 : ℕ} {s : Fin 4} {pcs : List SymPiece} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = r6) (hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hhi_le : ∀ raw, symQueensRawAff pAff r6 r12 = some raw → ∀ sp ∈ raw, sp.hi.eval k m ≤ (p : ℤ))
    (hopt : symQueensAff pAff r6 r12 s = some pcs) :
    SymCov pcs k m p (fun j => (queensSym p s j : ℤ)) := by
  simp only [symQueensAff] at hopt
  cases hraw : symQueensRawAff pAff r6 r12 with
  | none => rw [hraw] at hopt; cases hopt
  | some raw =>
    rw [hraw] at hopt
    have hcovR := symQueensRawAff_cov hp hr6 hr12 hp2 hp3 hraw
    have hleR := hhi_le raw hraw
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 =>
      cases hopt; exact hcovR
    | 1 =>
      cases hopt; intro j hj
      rcases hcovR j hj with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      dsimp only at hev
      have hlt := queensRawBase_lt hp2 hp3 hj
      refine ⟨⟨sp.lo, sp.hi, -sp.sl, aSub (aSub pAff (aC 1)) sp.off⟩,
        List.mem_map.mpr ⟨sp, hmem, rfl⟩, h0, hlo, hhi, ?_⟩
      dsimp only; simp only [queensSym, Aff3.eval_aSub, Aff3.eval_aC, hp]
      have : ((p - 1 - queensRawBase p j : ℕ) : ℤ) = (p : ℤ) - 1 - (queensRawBase p j : ℤ) := by omega
      linarith
    | 2 =>
      cases hopt; intro j hj
      have hj' : p - 1 - j < p := by omega
      rcases hcovR (p - 1 - j) hj' with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      dsimp only at hev
      have hsp_le := hleR sp hmem
      refine ⟨⟨aSub pAff sp.hi, aSub pAff sp.lo, -sp.sl, aAdd (aSc sp.sl (aSub pAff (aC 1))) sp.off⟩,
        List.mem_map.mpr ⟨sp, List.mem_reverse.mpr hmem, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · dsimp only; simp only [queensSym, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aSub, Aff3.eval_aC, hp]
        have hsub : ((p - 1 - j : ℕ) : ℤ) = (p : ℤ) - 1 - (j : ℤ) := by omega
        rw [hsub] at hev; rw [hev]; ring
    | 3 =>
      cases hopt; intro j hj
      have hj' : p - 1 - j < p := by omega
      rcases hcovR (p - 1 - j) hj' with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      dsimp only at hev
      have hsp_le := hleR sp hmem
      have hlt := queensRawBase_lt hp2 hp3 hj'
      refine ⟨⟨aSub pAff sp.hi, aSub pAff sp.lo, sp.sl, aSub (aSub pAff (aC 1)) (aAdd (aSc sp.sl (aSub pAff (aC 1))) sp.off)⟩,
        List.mem_map.mpr ⟨sp, List.mem_reverse.mpr hmem, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · dsimp only; simp only [queensSym, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aSub, Aff3.eval_aC, hp]
        have hsub : ((p - 1 - j : ℕ) : ℤ) = (p : ℤ) - 1 - (j : ℤ) := by omega
        have hsub2 : ((p - 1 - queensRawBase p (p - 1 - j) : ℕ) : ℤ) = (p : ℤ) - 1 - (queensRawBase p (p - 1 - j) : ℤ) := by omega
        rw [hsub] at hev; rw [hsub2, hev]; ring
    | n + 4 => omega

lemma symQueensRawAff_hi_le {pAff : Aff3} {r6 r12 : ℕ} {raw : List SymPiece} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = r6) (_hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hopt : symQueensRawAff pAff r6 r12 = some raw) :
    ∀ sp ∈ raw, sp.hi.eval k m ≤ (p : ℤ) := by
  simp only [symQueensRawAff] at hopt
  split_ifs at hopt with h2 hv1 hv2 h3 hv3 hv4 hvp
  · cases hopt
    have hmE := Aff3.eval_aHalf (k := k) (m := m) hv1
    have hcE := Aff3.eval_aHalf (k := k) (m := m) hv2
    have h8 : 8 ≤ p := hp2 (by omega)
    have hrem_0 : (0 : ℤ) ≤ (((r12 / 2) % 2 : ℕ) : ℤ) := by omega
    have hrem_1 : (((r12 / 2) % 2 : ℕ) : ℤ) ≤ 1 := by omega
    intro sp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · dsimp only; simp only [Aff3.eval_aAdd, Aff3.eval_aC]; omega
    · dsimp only; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aAdd, Aff3.eval_aC, hp]; omega
    · dsimp only; omega
  · cases hopt
    have hmE := Aff3.eval_aHalf (k := k) (m := m) hv3
    have hcE := Aff3.eval_aHalf (k := k) (m := m) hv4
    have h9 : 9 ≤ p := hp3 (by omega)
    have hrem_0 : (0 : ℤ) ≤ ((((r12 + 11) % 12 / 2) % 2 : ℕ) : ℤ) := by omega
    have hrem_1 : ((((r12 + 11) % 12 / 2) % 2 : ℕ) : ℤ) ≤ 1 := by omega
    intro sp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · dsimp only; simp only [Aff3.eval_aAdd, Aff3.eval_aC, Aff3.eval_aSub, hp] at hmE hcE ⊢; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aC, hp] at hmE ⊢; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aAdd, Aff3.eval_aC, hp] at hmE hcE ⊢; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
    · dsimp only; omega
  · cases hopt
    have hhE := Aff3.eval_aHalf (k := k) (m := m) hvp
    have hrem_le : ((r6 % 2 : ℕ) : ℤ) ≤ 1 := by omega
    intro sp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hrem_0 : (0 : ℤ) ≤ ((r6 % 2 : ℕ) : ℤ) := by omega
    rcases hmem with rfl | rfl <;> (dsimp only; omega)

/-- Split a queens piece `j ↦ sl * j + off` on `[lo, hi)` at the unique point (if any) where `sl * j + off = p - 1`,
    replacing that singleton's value with `Mm1` and shifting all other values by `+L`. -/
def splitLastQueensPiece (p L Mm1 : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) (sp : SymPiece) :
    Option (List SymPiece) :=
  let pm1 := aSub p (aC 1)
  let rhs := aSub pm1 sp.off
  if sp.sl = 0 then
    if rhs == aC 0 then some [⟨sp.lo, sp.hi, 0, Mm1⟩]
    else if linGeBool rhs 1 kmin plo qlo dlo phi qhi dhi ||
            linLeBool rhs (-1) kmin plo qlo dlo phi qhi dhi then
      some [⟨sp.lo, sp.hi, 0, aAdd L sp.off⟩]
    else none
  else if decide (rhs.c0 % sp.sl = 0) && decide (rhs.c1 % sp.sl = 0) && decide (rhs.c2 % sp.sl = 0) then
    let js : Aff3 := ⟨rhs.c0 / sp.sl, rhs.c1 / sp.sl, rhs.c2 / sp.sl⟩
    if linGeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi &&
       linGeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi then
      let pre := if linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi
                 then [⟨sp.lo, js, sp.sl, aAdd L sp.off⟩]
                 else if linLeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi then []
                 else []
      let mid := [⟨js, aAdd js (aC 1), 0, Mm1⟩]
      let post := if linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi
                  then [⟨aAdd js (aC 1), sp.hi, sp.sl, aAdd L sp.off⟩]
                  else []
      -- Verify both boundary tests were decisive!
      if (linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi ||
          linLeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi) &&
         (linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi ||
          linLeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi) then
        some (pre ++ mid ++ post)
      else none
    else if linLeBool (aSub js sp.lo) (-1) kmin plo qlo dlo phi qhi dhi ||
            linGeBool (aSub js sp.hi) 0 kmin plo qlo dlo phi qhi dhi then
      some [⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩]
    else none
  else
    -- Non-divisible by `sp.sl`: check parity/mod proves `sl * j + off ≠ p - 1` (specifically `sl = ±2`, odd diff)!
    if (decide (sp.sl % 2 = 0) && decide (rhs.c1 % 2 = 0) && decide (rhs.c2 % 2 = 0) && decide (rhs.c0 % 2 ≠ 0)) then
      some [⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩]
    else none

def flatMapOpt {α β : Type*} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, flatMapOpt f as with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

/-- Symbolic affine decomposition of `bandVal p L Mm1 isLast m1End md s`. -/
def symBandAff (isLast m1End : Bool) (md : Fin 3) (p : Aff3) (r6 r12 : ℕ) (s : Fin 4)
    (L Mm1 : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) : Option (List SymPiece) :=
  if !isLast then
    match md.1 with
    | 0 => some [⟨aC 0, p, 1, L⟩]
    | 1 => some [⟨aC 0, p, -1, aAdd L (aSub p (aC 1))⟩]
    | _ =>
      match symQueensAff p r6 r12 s with
      | none => none
      | some qp => some (qp.map fun sp => ⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩)
  else
    match md.1 with
    | 0 =>
      if m1End then some [⟨aC 0, aSub p (aC 1), 1, L⟩, ⟨aSub p (aC 1), p, 0, Mm1⟩]
      else some [⟨aC 0, aC 1, 0, Mm1⟩, ⟨aC 1, p, 1, aSub L (aC 1)⟩]
    | 1 =>
      if m1End then some [⟨aC 0, aSub p (aC 1), -1, aAdd L (aSub p (aC 2))⟩, ⟨aSub p (aC 1), p, 0, Mm1⟩]
      else some [⟨aC 0, aC 1, 0, Mm1⟩, ⟨aC 1, p, -1, aAdd L (aSub p (aC 1))⟩]
    | _ =>
      match symQueensAff p r6 r12 s with
      | none => none
      | some qp => flatMapOpt (splitLastQueensPiece p L Mm1 kmin plo qlo dlo phi qhi dhi) qp

/-- Pairwise subtraction of two `SymPiece` lists on the trapezoid (returns `none` if any pair is incomparable). -/
def subOnePair (kmin plo qlo dlo phi qhi dhi : ℤ) (p1 p2 : SymPiece) : Option (List SymPiece) :=
  let loOpt : Option Aff3 :=
    if p1.lo == p2.lo then some p1.lo
    else if linSubGeBool p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi then some p1.lo
    else if linSubGeBool p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi then some p2.lo
    else none
  let hiOpt : Option Aff3 :=
    if p1.hi == p2.hi then some p1.hi
    else if linSubGeBool p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi then some p1.hi
    else if linSubGeBool p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi then some p2.hi
    else none
  match loOpt, hiOpt with
  | some lo, some hi =>
    if linSubGeBool lo hi 0 kmin plo qlo dlo phi qhi dhi then some []
    else some [⟨lo, hi, p1.sl - p2.sl, aSub p1.off p2.off⟩]
  | _, _ => none

def subAff (pa pb : List SymPiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Option (List SymPiece) :=
  flatMapOpt (fun p1 => flatMapOpt (subOnePair kmin plo qlo dlo phi qhi dhi p1) pb) pa

lemma flatMapOpt_mem {α β : Type*} {f : α → Option (List β)} {l : List α} {out : List β}
    (h : flatMapOpt f l = some out) {a : α} (ha : a ∈ l) :
    ∃ xs, f a = some xs ∧ ∀ b ∈ xs, b ∈ out := by
  induction l generalizing out with
  | nil => cases ha
  | cons x xs ih =>
    simp only [flatMapOpt] at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some ys =>
      rw [hfx] at h
      cases hfr : flatMapOpt f xs with
      | none => rw [hfr] at h; cases h
      | some zs =>
        rw [hfr] at h; cases h
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact ⟨ys, hfx, fun b hb => List.mem_append_left zs hb⟩
        · rcases ih hfr hmem with ⟨ws, hfw, hsub⟩
          exact ⟨ws, hfw, fun b hb => List.mem_append_right ys (hsub b hb)⟩

lemma subAff_cov {pa pb out : List SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ} {p : ℕ}
    {fa fb : ℕ → ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hca : SymCov pa k m p fa) (hcb : SymCov pb k m p fb)
    (hopt : subAff pa pb kmin plo qlo dlo phi qhi dhi = some out) :
    SymCov out k m p (fun j => fa j - fb j) := by
  intro j hj
  rcases hca j hj with ⟨p1, hm1, h01, hlo1, hhi1, hev1⟩
  rcases hcb j hj with ⟨p2, hm2, h02, hlo2, hhi2, hev2⟩
  rcases flatMapOpt_mem hopt hm1 with ⟨row, hrow, hrow_sub⟩
  rcases flatMapOpt_mem hrow hm2 with ⟨cell, hcell, hcell_sub⟩
  simp only [subOnePair] at hcell
  generalize hL : (if (p1.lo == p2.lo) = true then some p1.lo
    else if linSubGeBool p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi = true then some p1.lo
    else if linSubGeBool p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi = true then some p2.lo
    else none) = loOpt at hcell
  generalize hH : (if (p1.hi == p2.hi) = true then some p1.hi
    else if linSubGeBool p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi = true then some p1.hi
    else if linSubGeBool p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi = true then some p2.hi
    else none) = hiOpt at hcell
  cases loOpt with
  | none => cases hcell
  | some lo =>
    cases hiOpt with
    | none => cases hcell
    | some hi =>
      have hlo_ok : 0 ≤ lo.eval k m ∧ (lo.eval k m).toNat ≤ j := by
        by_cases c0 : (p1.lo == p2.lo) = true
        · rw [if_pos c0] at hL; cases hL; exact ⟨h01, hlo1⟩
        · rw [if_neg c0] at hL
          by_cases c1 : linSubGeBool p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi = true
          · rw [if_pos c1] at hL; cases hL; exact ⟨h01, hlo1⟩
          · rw [if_neg c1] at hL
            by_cases c2 : linSubGeBool p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi = true
            · rw [if_pos c2] at hL; cases hL; exact ⟨h02, hlo2⟩
            · rw [if_neg c2] at hL; cases hL
      have hhi_ok : j < (hi.eval k m).toNat := by
        by_cases c0 : (p1.hi == p2.hi) = true
        · rw [if_pos c0] at hH; cases hH; exact hhi1
        · rw [if_neg c0] at hH
          by_cases c1 : linSubGeBool p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi = true
          · rw [if_pos c1] at hH; cases hH; exact hhi1
          · rw [if_neg c1] at hH
            by_cases c2 : linSubGeBool p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi = true
            · rw [if_pos c2] at hH; cases hH; exact hhi2
            · rw [if_neg c2] at hH; cases hH
      by_cases hemp : linSubGeBool lo hi 0 kmin plo qlo dlo phi qhi dhi = true
      · exfalso
        have hle := linSubGeBool_sound hqlo hqhi hk hlo hhi hemp; omega
      · dsimp only at hcell; rw [if_neg hemp] at hcell; cases hcell
        refine ⟨⟨lo, hi, p1.sl - p2.sl, aSub p1.off p2.off⟩,
          hrow_sub _ (hcell_sub _ (by simp)), hlo_ok.1, hlo_ok.2, hhi_ok, ?_⟩
        dsimp only; rw [Aff3.eval_aSub, hev1, hev2]; ring

lemma splitLastQueensPiece_cov {pAff L Mm1 : Aff3} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    {p Lnat Mm1nat j : ℕ} {sp : SymPiece} {out : List SymPiece}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hp : pAff.eval k m = (p : ℤ)) (hL : L.eval k m = (Lnat : ℤ)) (hM : Mm1.eval k m = (Mm1nat : ℤ))
    (hp_pos : 1 ≤ p)
    (h0 : 0 ≤ sp.lo.eval k m) (hjlo : (sp.lo.eval k m).toNat ≤ j) (hjhi : j < (sp.hi.eval k m).toNat)
    (hopt : splitLastQueensPiece pAff L Mm1 kmin plo qlo dlo phi qhi dhi sp = some out) :
    ∃ sp' ∈ out, 0 ≤ sp'.lo.eval k m ∧ (sp'.lo.eval k m).toNat ≤ j ∧ j < (sp'.hi.eval k m).toNat ∧
      (if sp.sl * (j : ℤ) + sp.off.eval k m = ((p - 1 : ℕ) : ℤ) then (Mm1nat : ℤ)
       else (Lnat : ℤ) + (sp.sl * (j : ℤ) + sp.off.eval k m)) =
      sp'.sl * (j : ℤ) + sp'.off.eval k m := by
  simp only [splitLastQueensPiece] at hopt
  have hpm1 : (aSub pAff (aC 1)).eval k m = ((p - 1 : ℕ) : ℤ) := by
    rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
  by_cases hsl0 : sp.sl = 0
  · rw [if_pos hsl0] at hopt
    by_cases hrhs0 : (aSub (aSub pAff (aC 1)) sp.off == aC 0) = true
    · rw [if_pos hrhs0] at hopt; cases hopt
      have hEq : aSub (aSub pAff (aC 1)) sp.off = aC 0 := beq_iff_eq.mp hrhs0
      have hval : sp.off.eval k m = ((p - 1 : ℕ) : ℤ) := by
        have := congrArg (fun x => Aff3.eval x k m) hEq
        rw [Aff3.eval_aSub, hpm1, Aff3.eval_aC] at this; omega
      refine ⟨⟨sp.lo, sp.hi, 0, Mm1⟩, by simp, h0, hjlo, hjhi, ?_⟩
      dsimp only; rw [hsl0, zero_mul, zero_add, hval, if_pos rfl, hM]; simp
    · rw [if_neg hrhs0] at hopt
      by_cases hrhs_ne : (linGeBool (aSub (aSub pAff (aC 1)) sp.off) 1 kmin plo qlo dlo phi qhi dhi ||
          linLeBool (aSub (aSub pAff (aC 1)) sp.off) (-1) kmin plo qlo dlo phi qhi dhi) = true
      · rw [if_pos hrhs_ne] at hopt; cases hopt
        have hne : sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
          simp only [Bool.or_eq_true] at hrhs_ne
          rcases hrhs_ne with h1 | h2
          · have := linGeBool_sound hqlo hqhi hk hlo hhi h1
            rw [Aff3.eval_aSub, hpm1] at this; omega
          · have := linLeBool_sound hqlo hqhi hk hlo hhi h2
            rw [Aff3.eval_aSub, hpm1] at this; omega
        refine ⟨⟨sp.lo, sp.hi, 0, aAdd L sp.off⟩, by simp, h0, hjlo, hjhi, ?_⟩
        dsimp only; rw [hsl0, zero_mul, zero_add, if_neg hne, Aff3.eval_aAdd, hL]; ring
      · rw [if_neg hrhs_ne] at hopt; cases hopt
  · rw [if_neg hsl0] at hopt
    let rhs := aSub (aSub pAff (aC 1)) sp.off
    by_cases hdiv : (decide (rhs.c0 % sp.sl = 0) && decide (rhs.c1 % sp.sl = 0) && decide (rhs.c2 % sp.sl = 0)) = true
    · rw [if_pos hdiv] at hopt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdiv
      rcases hdiv with ⟨⟨hd0, hd1⟩, hd2⟩
      let js : Aff3 := ⟨rhs.c0 / sp.sl, rhs.c1 / sp.sl, rhs.c2 / sp.sl⟩
      have hjs_mul : sp.sl * js.eval k m = ((p - 1 : ℕ) : ℤ) - sp.off.eval k m := by
        have h0' : sp.sl * (rhs.c0 / sp.sl) = rhs.c0 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd0)
        have h1' : sp.sl * (rhs.c1 / sp.sl) = rhs.c1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd1)
        have h2' : sp.sl * (rhs.c2 / sp.sl) = rhs.c2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd2)
        have h1k : sp.sl * (rhs.c1 / sp.sl * k) = rhs.c1 * k := by rw [← mul_assoc, h1']
        have h2m : sp.sl * (rhs.c2 / sp.sl * m) = rhs.c2 * m := by rw [← mul_assoc, h2']
        have hev : sp.sl * js.eval k m = rhs.eval k m := by
          simp only [js, Aff3.eval]; rw [mul_add, mul_add, h0', h1k, h2m]
        rw [hev]; dsimp only [rhs]; rw [Aff3.eval_aSub, hpm1]
      by_cases hin : (linGeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi &&
          linGeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi) = true
      · rw [if_pos hin] at hopt
        by_cases hdec : ((linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi ||
            linLeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi) &&
            (linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi ||
            linLeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi)) = true
        · rw [if_pos hdec] at hopt; cases hopt
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hin hdec
          have hjs_ge : sp.lo.eval k m ≤ js.eval k m := by
            have := linGeBool_sound hqlo hqhi hk hlo hhi hin.1; rw [Aff3.eval_aSub] at this; omega
          have hjs_lt : js.eval k m + 1 ≤ sp.hi.eval k m := by
            have := linGeBool_sound hqlo hqhi hk hlo hhi hin.2; rw [Aff3.eval_aSub] at this; omega
          have hjs0 : 0 ≤ js.eval k m := by omega
          by_cases hlt : (j : ℤ) < js.eval k m
          · have hpre_t : linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi = true := by
              rcases hdec.1 with h1 | h2
              · exact h1
              · exfalso; have := linLeBool_sound hqlo hqhi hk hlo hhi h2; rw [Aff3.eval_aSub] at this; omega
            have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
              intro heq
              have h0z : sp.sl * ((j : ℤ) - js.eval k m) = 0 := by
                have := hjs_mul; linarith
              rcases mul_eq_zero.mp h0z with h | h <;> omega
            refine ⟨⟨sp.lo, js, sp.sl, aAdd L sp.off⟩, ?_, h0, hjlo, by dsimp only; omega, ?_⟩
            · dsimp only [js, rhs] at hpre_t ⊢; simp [hpre_t]
            · dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
          · by_cases heq : (j : ℤ) = js.eval k m
            · refine ⟨⟨js, aAdd js (aC 1), 0, Mm1⟩, by dsimp only [js, rhs]; simp, hjs0, by dsimp only; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, ?_⟩
              dsimp only; rw [heq, hjs_mul]; simp [hM]
            · have hpost_t : linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi = true := by
                rcases hdec.2 with h1 | h2
                · exact h1
                · exfalso; have := linLeBool_sound hqlo hqhi hk hlo hhi h2; rw [Aff3.eval_aSub] at this; omega
              have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
                intro hq
                have h0z : sp.sl * ((j : ℤ) - js.eval k m) = 0 := by
                  have := hjs_mul; linarith
                rcases mul_eq_zero.mp h0z with h | h <;> omega
              refine ⟨⟨aAdd js (aC 1), sp.hi, sp.sl, aAdd L sp.off⟩, ?_,
                by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, hjhi, ?_⟩
              · dsimp only [js, rhs] at hpost_t ⊢; simp [hpost_t]
              · dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
        · rw [if_neg hdec] at hopt; cases hopt
      · rw [if_neg hin] at hopt
        by_cases hout : (linLeBool (aSub js sp.lo) (-1) kmin plo qlo dlo phi qhi dhi ||
            linGeBool (aSub js sp.hi) 0 kmin plo qlo dlo phi qhi dhi) = true
        · rw [if_pos hout] at hopt; cases hopt
          have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
            intro hq
            have hjeq : (j : ℤ) = js.eval k m := by
              have h0z : sp.sl * ((j : ℤ) - js.eval k m) = 0 := by
                have := hjs_mul; linarith
              rcases mul_eq_zero.mp h0z with h | h <;> omega
            simp only [Bool.or_eq_true] at hout
            rcases hout with h1 | h2
            · have := linLeBool_sound hqlo hqhi hk hlo hhi h1; rw [Aff3.eval_aSub] at this; omega
            · have := linGeBool_sound hqlo hqhi hk hlo hhi h2; rw [Aff3.eval_aSub] at this; omega
          refine ⟨⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩, by simp, h0, hjlo, hjhi, ?_⟩
          dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
        · rw [if_neg hout] at hopt; cases hopt
    · rw [if_neg hdiv] at hopt
      by_cases hpar : (decide (sp.sl % 2 = 0) && decide (rhs.c1 % 2 = 0) && decide (rhs.c2 % 2 = 0) && decide (rhs.c0 % 2 ≠ 0)) = true
      · rw [if_pos hpar] at hopt; cases hopt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar
        rcases hpar with ⟨⟨⟨hsl2, hc1⟩, hc2⟩, hc0⟩
        have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
          intro hq
          have hrhs_eq : rhs.eval k m = sp.sl * (j : ℤ) := by
            dsimp only [rhs]; rw [Aff3.eval_aSub, hpm1]; omega
          have hmul_j : (sp.sl * (j : ℤ)) % 2 = 0 := by rw [Int.mul_emod, hsl2]; simp
          have hmul1 : (rhs.c1 * k) % 2 = 0 := by rw [Int.mul_emod, hc1]; simp
          have hmul2 : (rhs.c2 * m) % 2 = 0 := by rw [Int.mul_emod, hc2]; simp
          simp only [Aff3.eval] at hrhs_eq
          omega
        refine ⟨⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩, by simp, h0, hjlo, hjhi, ?_⟩
        dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
      · rw [if_neg hpar] at hopt; cases hopt

lemma symBandAff_cov {isLast m1End : Bool} {md : Fin 3} {pAff L Mm1 : Aff3} {r6 r12 : ℕ} {s : Fin 4}
    {kmin plo qlo dlo phi qhi dhi k m : ℤ} {p Lnat Mm1nat : ℕ} {pcs : List SymPiece}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hp : pAff.eval k m = (p : ℤ)) (hL : L.eval k m = (Lnat : ℤ)) (hM : Mm1.eval k m = (Mm1nat : ℤ))
    (hr6 : p % 6 = r6) (hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hopt : symBandAff isLast m1End md pAff r6 r12 s L Mm1 kmin plo qlo dlo phi qhi dhi = some pcs) :
    SymCov pcs k m p (fun j => (bandVal p Lnat Mm1nat isLast m1End md s j : ℤ)) := by
  have hhi_le : ∀ raw, symQueensRawAff pAff r6 r12 = some raw → ∀ sp ∈ raw, sp.hi.eval k m ≤ (p : ℤ) :=
    fun raw hr => symQueensRawAff_hi_le hp hr6 hr12 hp2 hp3 hr
  cases isLast with
  | false =>
    simp only [symBandAff, Bool.not_false, ↓reduceIte] at hopt
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      cases hopt; intro j hj
      refine ⟨⟨aC 0, pAff, 1, L⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by rw [hp]; omega, ?_⟩
      simp only [bandVal, bandMap, Bool.not_false, ↓reduceIte, hL]; omega
    | 1 =>
      cases hopt; intro j hj
      refine ⟨⟨aC 0, pAff, -1, aAdd L (aSub pAff (aC 1))⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by rw [hp]; omega, ?_⟩
      simp only [bandVal, bandMap, Bool.not_false, ↓reduceIte, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hL, hp]; omega
    | 2 =>
      cases hq : symQueensAff pAff r6 r12 s with
      | none => rw [hq] at hopt; cases hopt
      | some qp =>
        rw [hq] at hopt; cases hopt
        have hcovQ := symQueensAff_cov hp hr6 hr12 hp2 hp3 hhi_le hq
        intro j hj
        rcases hcovQ j hj with ⟨sp, hmem, h0, hjlo, hjhi, hev⟩
        dsimp only at hev
        refine ⟨⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩, List.mem_map.mpr ⟨sp, hmem, rfl⟩, h0, hjlo, hjhi, ?_⟩
        dsimp only; simp only [bandVal, bandMap, Bool.not_false, ↓reduceIte, Aff3.eval_aAdd, hL]
        omega
    | n + 3 => omega
  | true =>
    simp only [symBandAff, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopt
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      cases m1End with
      | true =>
        cases hopt; intro j hj
        by_cases he : j = p - 1
        · refine ⟨⟨aSub pAff (aC 1), pAff, 0, Mm1⟩, by simp, by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega,
            by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 0, aSub pAff (aC 1), 1, L⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC],
            by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, hL]; omega
      | false =>
        cases hopt; intro j hj
        by_cases he : j = 0
        · refine ⟨⟨aC 0, aC 1, 0, Mm1⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 1, pAff, 1, aSub L (aC 1)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega,
            by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, Aff3.eval_aSub, Aff3.eval_aC, hL]; omega
    | 1 =>
      cases m1End with
      | true =>
        cases hopt; intro j hj
        by_cases he : j = p - 1
        · refine ⟨⟨aSub pAff (aC 1), pAff, 0, Mm1⟩, by simp, by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega,
            by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 0, aSub pAff (aC 1), -1, aAdd L (aSub pAff (aC 2))⟩, by simp, by simp [Aff3.eval_aC],
            by simp [Aff3.eval_aC], by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hL, hp]; omega
      | false =>
        cases hopt; intro j hj
        by_cases he : j = 0
        · refine ⟨⟨aC 0, aC 1, 0, Mm1⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 1, pAff, -1, aAdd L (aSub pAff (aC 1))⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega,
            by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hL, hp]; omega
    | 2 =>
      cases hq : symQueensAff pAff r6 r12 s with
      | none => rw [hq] at hopt; cases hopt
      | some qp =>
        rw [hq] at hopt
        have hcovQ := symQueensAff_cov hp hr6 hr12 hp2 hp3 hhi_le hq
        intro j hj
        rcases hcovQ j hj with ⟨sp, hmem, h0, hjlo, hjhi, hev⟩
        dsimp only at hev
        rcases flatMapOpt_mem hopt hmem with ⟨sub, hsub, hsub_in⟩
        rcases splitLastQueensPiece_cov hqlo hqhi hk hlo hhi hp hL hM (by omega) h0 hjlo hjhi hsub with
          ⟨sp', hsp'm, h0', hjlo', hjhi', hev'⟩
        refine ⟨sp', hsub_in sp' hsp'm, h0', hjlo', hjhi', ?_⟩
        dsimp only; simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : queensSym p s j = p - 1
        · rw [if_pos hv]
          have hcond : sp.sl * (j : ℤ) + sp.off.eval k m = ((p - 1 : ℕ) : ℤ) := by rw [← hev, hv]
          rw [if_pos hcond] at hev'; exact hev'
        · rw [if_neg hv]
          have hcond : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by rw [← hev]; omega
          rw [if_neg hcond, ← hev] at hev'; push_cast; exact hev'
    | n + 3 => omega

/-- Unified symbolic band-layout specification for ALL of Regime A (Theorem M),
    Regime B1 (9-band), Regime B2 (6-band), and concrete small-r bases! -/
structure BandSpec where
  aAff : Aff3
  p1Aff : Aff3
  p2Aff : Aff3
  hAff : Aff3
  ra6 : ℕ
  ra12 : ℕ
  rp1_6 : ℕ
  rp1_12 : ℕ
  rp2_6 : ℕ
  rp2_12 : ℕ
  nBands : ℕ
  hs : ℕ
  m1End : Bool
  g1 : Fin 3 → ℕ
  g2 : Fin 3 → ℕ
  g3 : Fin 3 → ℕ
  m1 : Fin 3 → Fin 3
  m2 : Fin 3 → Fin 3
  m3 : Fin 3 → Fin 3
  s1 : Fin 4
  s2 : Fin 4
  s3 : Fin 4
  kmin : ℤ
  plo : ℤ
  qlo : ℤ
  dlo : ℤ
  phi : ℤ
  qhi : ℤ
  dhi : ℤ

def BandSpec.use1 (sp : BandSpec) : Bool := sp.p1Aff != aC 0
def BandSpec.use2 (sp : BandSpec) : Bool := sp.p2Aff != aC 0
def BandSpec.use3 (sp : BandSpec) : Bool := sp.aAff != aC 0

def BandSpec.roleSlot (sp : BandSpec) (r : Fin 9) : ℕ :=
  match r.1 with
  | 0 => sp.g1 0 | 1 => sp.g1 1 | 2 => sp.g1 2
  | 3 => sp.g2 0 | 4 => sp.g2 1 | 5 => sp.g2 2
  | 6 => sp.g3 0 | 7 => sp.g3 1 | _ => sp.g3 2

def BandSpec.roleActive (sp : BandSpec) (r : Fin 9) : Bool :=
  if r.1 < 3 then sp.use1 else if r.1 < 6 then sp.use2 else sp.use3

def BandSpec.roleSizeAff (sp : BandSpec) (r : Fin 9) : Aff3 :=
  if r.1 < 3 then sp.p1Aff else if r.1 < 6 then sp.p2Aff else sp.aAff

/-- Explicit literal list of `Fin 9` so kernel reduction NEVER unfolds `List.finRange 9`! -/
def fin9List : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

lemma mem_fin9List (r : Fin 9) : r ∈ fin9List := by
  fin_cases r <;> simp [fin9List]

/-- Look up which active role `r : Fin 9` occupies band slot `bi`. -/
def BandSpec.slotRole (sp : BandSpec) (bi : ℕ) : Option (Fin 9) :=
  fin9List.find? fun r => sp.roleActive r && decide (sp.roleSlot r = bi)

def BandSpec.slotSizeAff (sp : BandSpec) (bi : ℕ) : Aff3 :=
  match sp.slotRole bi with
  | some r => sp.roleSizeAff r
  | none => aC 0

def BandSpec.slotStartAff (sp : BandSpec) : ℕ → Aff3
  | 0 => if sp.hs = 0 then aAdd (aAdd sp.p1Aff sp.p2Aff) sp.hAff else aAdd sp.p1Aff sp.p2Aff
  | bi + 1 =>
    let prev := sp.slotStartAff bi
    let sz := sp.slotSizeAff bi
    let nxt := aAdd prev sz
    if bi + 1 = sp.hs then aAdd nxt sp.hAff else nxt

def BandSpec.LHAff (sp : BandSpec) : Aff3 :=
  if sp.hs = 0 then aAdd sp.p1Aff sp.p2Aff
  else if sp.hs = sp.nBands then aAdd (sp.slotStartAff (sp.nBands - 1)) (aSub (sp.slotSizeAff (sp.nBands - 1)) (aC 1))
  else aAdd (sp.slotStartAff (sp.hs - 1)) (sp.slotSizeAff (sp.hs - 1))

def BandSpec.MAff (sp : BandSpec) : Aff3 :=
  aAdd (aAdd (aSc 3 sp.aAff) (aSc 5 (aAdd sp.p1Aff sp.p2Aff))) sp.hAff

/-- Build the full list of tagged symbolic arc pieces `Fin 13 × SymPiece` for a `BandSpec`. -/
def BandSpec.buildTaggedPcs (sp : BandSpec) : Option (List (Fin 13 × SymPiece)) :=
  let MAff := sp.MAff
  let Mm1 := aSub MAff (aC 1)
  let Mm2 := aSub MAff (aC 2)
  let lastB := sp.nBands - 1
  let sub := fun pa pb => subAff pa pb sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let mkBand := fun (bi : ℕ) (md : Fin 3) (pA : Aff3) (r6 r12 : ℕ) (s : Fin 4) =>
    symBandAff (decide (bi = lastB)) sp.m1End md pA r6 r12 s (sp.slotStartAff bi) Mm1
      sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let g1Opt : Option (List (Fin 13 × SymPiece)) :=
    if !sp.use1 then some []
    else do
      let x1 ← mkBand (sp.g1 0) (sp.m1 0) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let y1 ← mkBand (sp.g1 1) (sp.m1 1) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let z1 ← mkBand (sp.g1 2) (sp.m1 2) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let i1 := [⟨aC 0, sp.p1Aff, 1, aC 0⟩]
      let t1 := [⟨aC 0, sp.p1Aff, -1, Mm2⟩]
      let d1 ← sub x1 t1
      let d2 ← sub y1 x1
      let d3 ← sub z1 y1
      let d4 ← sub i1 z1
      some ([(0, ⟨aC 0, sp.p1Aff, -2, Mm2⟩)] ++
            d1.map (1, ·) ++ d2.map (2, ·) ++ d3.map (3, ·) ++ d4.map (4, ·))
  let g2Opt : Option (List (Fin 13 × SymPiece)) :=
    if !sp.use2 then some []
    else do
      let x2 ← mkBand (sp.g2 0) (sp.m2 0) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let y2 ← mkBand (sp.g2 1) (sp.m2 1) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let z2 ← mkBand (sp.g2 2) (sp.m2 2) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let i2 := [⟨aC 0, sp.p2Aff, 1, sp.p1Aff⟩]
      let t2 := [⟨aC 0, sp.p2Aff, -1, aSub Mm2 sp.p1Aff⟩]
      let d6 ← sub x2 t2
      let d7 ← sub y2 x2
      let d8 ← sub z2 y2
      let d9 ← sub i2 z2
      some ([(5, ⟨aC 0, sp.p2Aff, -2, aSub Mm2 (aSc 2 sp.p1Aff)⟩)] ++
            d6.map (6, ·) ++ d7.map (7, ·) ++ d8.map (8, ·) ++ d9.map (9, ·))
  let g3Opt : Option (List (Fin 13 × SymPiece)) :=
    if !sp.use3 then some []
    else do
      let x3 ← mkBand (sp.g3 0) (sp.m3 0) sp.aAff sp.ra6 sp.ra12 sp.s3
      let y3 ← mkBand (sp.g3 1) (sp.m3 1) sp.aAff sp.ra6 sp.ra12 sp.s3
      let z3 ← mkBand (sp.g3 2) (sp.m3 2) sp.aAff sp.ra6 sp.ra12 sp.s3
      let d10 ← sub y3 x3
      let d11 ← sub z3 y3
      let d12 ← sub x3 z3
      some (d10.map (10, ·) ++ d11.map (11, ·) ++ d12.map (12, ·))
  match g1Opt, g2Opt, g3Opt with
  | some p1s, some p2s, some p3s => some (p1s ++ p2s ++ p3s)
  | _, _, _ => none

def BandSpec.preOk (sp : BandSpec) : Bool :=
  let ge := fun L rhs => linGeBool L rhs sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let activeRoles := fin9List.filter sp.roleActive
  let slotsOk :=
    decide (0 < sp.nBands) && decide (sp.hs ≤ sp.nBands) &&
    decide (activeRoles.length = sp.nBands) &&
    activeRoles.all (fun r => decide (sp.roleSlot r < sp.nBands)) &&
    (List.range sp.nBands).all (fun bi =>
      match sp.slotRole bi with
      | some r => decide (sp.roleSlot r = bi)
      | none => false) &&
    activeRoles.all (fun r1 => activeRoles.all (fun r2 =>
      decide (r1 = r2) || decide (sp.roleSlot r1 ≠ sp.roleSlot r2)))
  let sizesOk :=
    decide (0 < sp.qlo) && decide (0 < sp.qhi) &&
    ge sp.aAff 0 && ge sp.p1Aff 0 && ge sp.p2Aff 0 && ge sp.hAff 0 &&
    (!sp.use1 || (ge sp.p1Aff 1 && (decide (sp.rp1_6 ≠ 2) || ge sp.p1Aff 8) && (decide (sp.rp1_6 ≠ 3) || ge sp.p1Aff 9))) &&
    (!sp.use2 || (ge sp.p2Aff 1 && (decide (sp.rp2_6 ≠ 2) || ge sp.p2Aff 8) && (decide (sp.rp2_6 ≠ 3) || ge sp.p2Aff 9))) &&
    (!sp.use3 || (ge sp.aAff 1 && (decide (sp.ra6 ≠ 2) || ge sp.aAff 8) && (decide (sp.ra6 ≠ 3) || ge sp.aAff 9)))
  let endOk :=
    let lastStart := sp.slotStartAff (sp.nBands - 1)
    let lastSz := sp.slotSizeAff (sp.nBands - 1)
    let endPos := aAdd lastStart (aSub lastSz (aC 1))
    let endPosH := if sp.hs = sp.nBands then aAdd endPos sp.hAff else endPos
    let bAff := aAdd sp.p1Aff sp.p2Aff
    endPosH == aSub (aSub sp.MAff (aC 1)) bAff
  slotsOk && sizesOk && endOk

/-- Decidable check that active roles form a bijection onto `0 .. nBands - 1`, all sizes are valid,
    and all symbolic arc pieces pass `checkTrapezoidBool`. -/
def checkBandSpec (sp : BandSpec) : Bool :=
  if sp.preOk then
    match sp.buildTaggedPcs with
    | some tpcs => checkTrapezoidBool (tpcs.map Prod.snd) sp.hAff sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
    | none => false
  else false

set_option maxHeartbeats 800000 in
/-- Soundness of `checkBandSpec`: ONE universal theorem that proves `HasStateU` for EVERY
    Regime A (Theorem M), Regime B1 (9-band), Regime B2 (6-band), and concrete small-r spec! -/
lemma hasStateU_of_checkBandSpec (sp : BandSpec) (hcheck : checkBandSpec sp = true)
    {ks_H : List ℕ} (hG : HasCycleGDL ks_H)
    (k m : ℤ) (a p1 p2 : ℕ)
    (hk : sp.kmin ≤ k)
    (hlo : sp.plo * k + sp.dlo ≤ sp.qlo * m)
    (hhi : sp.qhi * m ≤ sp.phi * k + sp.dhi)
    (ha_eq : sp.aAff.eval k m = (a : ℤ))
    (hp1_eq : sp.p1Aff.eval k m = (p1 : ℤ))
    (hp2_eq : sp.p2Aff.eval k m = (p2 : ℤ))
    (hh_eq : sp.hAff.eval k m = (ks_H.sum : ℤ))
    (hra6 : a ≠ 0 → a % 6 = sp.ra6) (hra12 : a ≠ 0 → (a % 6 = 2 ∨ a % 6 = 3) → a % 12 = sp.ra12)
    (hrp1_6 : p1 ≠ 0 → p1 % 6 = sp.rp1_6) (hrp1_12 : p1 ≠ 0 → (p1 % 6 = 2 ∨ p1 % 6 = 3) → p1 % 12 = sp.rp1_12)
    (hrp2_6 : p2 ≠ 0 → p2 % 6 = sp.rp2_6) (hrp2_12 : p2 ≠ 0 → (p2 % 6 = 2 ∨ p2 % 6 = 3) → p2 % 12 = sp.rp2_12) :
    HasStateU (ks_H ++ List.replicate a 3) (List.replicate (p1 + p2) 5) := by
  simp only [checkBandSpec] at hcheck
  by_cases hpre : sp.preOk = true
  · rw [if_pos hpre] at hcheck
    cases htp : sp.buildTaggedPcs with
    | none => rw [htp] at hcheck; cases hcheck
    | some tpcs =>
      rw [htp] at hcheck
      simp only [BandSpec.preOk, Bool.and_eq_true] at hpre
      rcases hpre with ⟨⟨hslots, hsizes⟩, hendOk⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hslots hsizes
      rcases hslots with ⟨⟨⟨⟨⟨hnB_pos, hhs_le⟩, hact_len⟩, hact_lt⟩, hslot_bi⟩, hact_inj⟩
      rcases hsizes with ⟨⟨⟨⟨⟨⟨⟨⟨hqlo, hqhi⟩, ha0⟩, hp10⟩, hp20⟩, hh0⟩, hu1⟩, hu2⟩, hu3⟩
      have hge := fun {L rhs} (hb : linGeBool L rhs sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true) =>
        linGeBool_sound hqlo hqhi hk hlo hhi hb
      have hu1_pos : sp.use1 = true → 1 ≤ p1 := by
        intro hu; rcases hu1 with h | h
        · rw [hu] at h; cases h
        · have := hge h.1.1; omega
      have hu2_pos : sp.use2 = true → 1 ≤ p2 := by
        intro hu; rcases hu2 with h | h
        · rw [hu] at h; cases h
        · have := hge h.1.1; omega
      have hu3_pos : sp.use3 = true → 1 ≤ a := by
        intro hu; rcases hu3 with h | h
        · rw [hu] at h; cases h
        · have := hge h.1.1; omega
      have hu1_zero : sp.use1 = false → p1 = 0 := by
        intro hu; simp only [BandSpec.use1, bne_eq_false_iff_eq] at hu
        rw [hu, Aff3.eval_aC] at hp1_eq; omega
      have hu2_zero : sp.use2 = false → p2 = 0 := by
        intro hu; simp only [BandSpec.use2, bne_eq_false_iff_eq] at hu
        rw [hu, Aff3.eval_aC] at hp2_eq; omega
      have hu3_zero : sp.use3 = false → a = 0 := by
        intro hu; simp only [BandSpec.use3, bne_eq_false_iff_eq] at hu
        rw [hu, Aff3.eval_aC] at ha_eq; omega
      have h23_aux : ∀ {A : Aff3} {u : Bool} {r6 v : ℕ}, A.eval k m = (v : ℤ) → (v ≠ 0 → v % 6 = r6) →
          (u = false → v = 0) →
          ((!u) = true ∨ ((linGeBool A 1 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true ∧
            (r6 ≠ 2 ∨ linGeBool A 8 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true)) ∧
            (r6 ≠ 3 ∨ linGeBool A 9 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true))) →
          (v % 6 = 2 → 8 ≤ v) ∧ (v % 6 = 3 → 9 ≤ v) := by
        intro A u r6 v heq hr6 hz hu
        have hnz : ∀ hne : v ≠ 0, (r6 ≠ 2 ∨ linGeBool A 8 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true) ∧
            (r6 ≠ 3 ∨ linGeBool A 9 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true) := fun hne => by
          have ht : u = true := by cases h : u; exact absurd (hz h) hne; rfl
          rcases hu with hf | ⟨⟨_, h2⟩, h3⟩; rw [ht] at hf; cases hf; exact ⟨h2, h3⟩
        exact ⟨fun h2 => by rcases (hnz (by omega)).1 with h | h; exact absurd ((hr6 (by omega)).symm.trans h2) h; have := hge h; omega,
               fun h3 => by rcases (hnz (by omega)).2 with h | h; exact absurd ((hr6 (by omega)).symm.trans h3) h; have := hge h; omega⟩
      have ⟨hp1_2, hp1_3⟩ := h23_aux hp1_eq hrp1_6 hu1_zero hu1
      have ⟨hp2_2, hp2_3⟩ := h23_aux hp2_eq hrp2_6 hu2_zero hu2
      have ⟨ha_2, ha_3⟩ := h23_aux ha_eq hra6 hu3_zero hu3
      -- Evaluate M, b, L_H, and slot starts/sizes at (k, m)!
      let h := ks_H.sum
      let b := p1 + p2
      let M := 3 * a + 5 * b + h
      have hMAff : sp.MAff.eval k m = (M : ℤ) := by
        simp only [BandSpec.MAff, Aff3.eval_aAdd, Aff3.eval_aSc, ha_eq, hp1_eq, hp2_eq, hh_eq, M, b, h]; push_cast; ring
      have hslot_sz_nonneg : ∀ bi, 0 ≤ (sp.slotSizeAff bi).eval k m := by
        intro bi; simp only [BandSpec.slotSizeAff]
        cases sp.slotRole bi with
        | none => simp [Aff3.eval_aC]
        | some r =>
          simp only [BandSpec.roleSizeAff]
          split_ifs <;> omega
      have hslot_st_ge_b : ∀ bi, (b : ℤ) ≤ (sp.slotStartAff bi).eval k m := by
        intro bi
        induction bi with
        | zero =>
          simp only [BandSpec.slotStartAff]
          split_ifs <;> simp only [Aff3.eval_aAdd, hp1_eq, hp2_eq, hh_eq, b] <;> omega
        | succ n ih =>
          simp only [BandSpec.slotStartAff]
          have hs := hslot_sz_nonneg n
          split_ifs <;> simp only [Aff3.eval_aAdd, hh_eq] <;> omega
      have hslot_st_mono : ∀ bi1 bi2, bi1 < bi2 →
          (sp.slotStartAff bi1).eval k m + (sp.slotSizeAff bi1).eval k m ≤ (sp.slotStartAff bi2).eval k m := by
        intro bi1 bi2 hlt
        induction bi2 with
        | zero => omega
        | succ n ih =>
          by_cases he : bi1 = n
          · subst he
            simp only [BandSpec.slotStartAff]
            split_ifs <;> simp only [Aff3.eval_aAdd, hh_eq] <;> omega
          · have ih' := ih (by omega)
            have hs := hslot_sz_nonneg n
            simp only [BandSpec.slotStartAff]
            split_ifs <;> simp only [Aff3.eval_aAdd, hh_eq] <;> omega
      have hrole_bi : ∀ r : Fin 9, sp.roleActive r = true →
          sp.roleSlot r < sp.nBands ∧ sp.slotRole (sp.roleSlot r) = some r := by
        intro r hr
        have hmem : r ∈ fin9List.filter sp.roleActive := List.mem_filter.mpr ⟨mem_fin9List r, hr⟩
        have hlt := hact_lt r hmem
        refine ⟨hlt, ?_⟩
        have hsr := hslot_bi (sp.roleSlot r) (List.mem_range.mpr hlt)
        cases hq : sp.slotRole (sp.roleSlot r) with
        | none => rw [hq] at hsr; cases hsr
        | some r' =>
          rw [hq] at hsr
          simp only [decide_eq_true_eq] at hsr
          have hr'_in : r' ∈ fin9List.filter sp.roleActive := by
            have hf := List.find?_some hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
            exact List.mem_filter.mpr ⟨mem_fin9List r', hf.1⟩
          have hinj := hact_inj r hmem r' hr'_in
          rcases hinj with rfl | hne
          · rfl
          · exact absurd hsr.symm hne
      have hlast_sz_pos : 1 ≤ (sp.slotSizeAff (sp.nBands - 1)).eval k m := by
        have hsr := hslot_bi (sp.nBands - 1) (List.mem_range.mpr (by omega))
        cases hq : sp.slotRole (sp.nBands - 1) with
        | none => rw [hq] at hsr; cases hsr
        | some r =>
          have hf := List.find?_some hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          simp only [BandSpec.slotSizeAff, hq, BandSpec.roleSizeAff]
          simp only [BandSpec.roleActive] at hf
          split_ifs at hf ⊢
          · have := hu1_pos hf.1; omega
          · have := hu2_pos hf.1; omega
          · have := hu3_pos hf.1; omega
      have hendEq : (if sp.hs = sp.nBands then
            (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1) + (h : ℤ)
          else (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1)) =
          (M : ℤ) - 1 - (b : ℤ) := by
        have hEq := beq_iff_eq.mp hendOk
        by_cases htop : sp.hs = sp.nBands
        · rw [if_pos htop] at hEq ⊢
          have hv := congrArg (fun x => Aff3.eval x k m) hEq
          simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hMAff, hp1_eq, hp2_eq, hh_eq] at hv
          omega
        · rw [if_neg htop] at hEq ⊢
          have hv := congrArg (fun x => Aff3.eval x k m) hEq
          simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hMAff, hp1_eq, hp2_eq] at hv
          omega
      have hM_pos : 1 ≤ M := by
        have := hslot_st_ge_b (sp.nBands - 1); omega
      let L_H : ℕ := (sp.LHAff.eval k m).toNat
      have hLH_eval : sp.LHAff.eval k m = (L_H : ℤ) := by
        have hge_b : (b : ℤ) ≤ sp.LHAff.eval k m := by
          simp only [BandSpec.LHAff]
          split_ifs with hz htop
          · simp only [Aff3.eval_aAdd, hp1_eq, hp2_eq, b]; omega
          · have := hslot_st_ge_b (sp.nBands - 1)
            simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]; omega
          · have := hslot_st_ge_b (sp.hs - 1); have := hslot_sz_nonneg (sp.hs - 1)
            simp only [Aff3.eval_aAdd]; omega
        dsimp only [L_H]; exact (Int.toNat_of_nonneg (by omega)).symm
      have hLH_lo : b ≤ L_H := by
        have : (b : ℤ) ≤ sp.LHAff.eval k m := by
          simp only [BandSpec.LHAff]
          split_ifs with hz htop
          · simp only [Aff3.eval_aAdd, hp1_eq, hp2_eq, b]; omega
          · have := hslot_st_ge_b (sp.nBands - 1)
            simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]; omega
          · have := hslot_st_ge_b (sp.hs - 1); have := hslot_sz_nonneg (sp.hs - 1)
            simp only [Aff3.eval_aAdd]; omega
        omega
      have hLH_vs_slot : ∀ bi < sp.nBands,
          (bi < sp.hs → (if bi = sp.nBands - 1 then (sp.slotStartAff bi).eval k m + (sp.slotSizeAff bi).eval k m - 1
                         else (sp.slotStartAff bi).eval k m + (sp.slotSizeAff bi).eval k m) ≤ (L_H : ℤ)) ∧
          (sp.hs ≤ bi → (L_H : ℤ) + (h : ℤ) ≤ (sp.slotStartAff bi).eval k m) := by
        intro bi hbi
        constructor
        · intro hlt
          by_cases htop : sp.hs = sp.nBands
          · have h1 : sp.LHAff.eval k m =
                (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1) := by
              simp only [BandSpec.LHAff, if_neg (by omega : sp.hs ≠ 0), if_pos htop, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]
            by_cases he : bi = sp.nBands - 1
            · subst he; rw [if_pos rfl]; omega
            · rw [if_neg he]; have hm := hslot_st_mono bi (sp.nBands - 1) (by omega); omega
          · have hne0 : sp.hs ≠ 0 := by omega
            have h1 : sp.LHAff.eval k m = (sp.slotStartAff (sp.hs - 1)).eval k m + (sp.slotSizeAff (sp.hs - 1)).eval k m := by
              simp only [BandSpec.LHAff, if_neg hne0, if_neg htop, Aff3.eval_aAdd]
            rw [if_neg (by omega : bi ≠ sp.nBands - 1)]
            by_cases he : bi = sp.hs - 1
            · subst he; omega
            · have hm := hslot_st_mono bi (sp.hs - 1) (by omega); have hs0 := hslot_sz_nonneg (sp.hs - 1); omega
        · intro hge'
          have htop : sp.hs ≠ sp.nBands := by omega
          have hst_hs : (L_H : ℤ) + (h : ℤ) ≤ (sp.slotStartAff sp.hs).eval k m := by
            rcases Nat.eq_zero_or_pos sp.hs with hz | hpos
            · simp only [BandSpec.slotStartAff, BandSpec.LHAff, hz, ↓reduceIte, Aff3.eval_aAdd, hp1_eq, hp2_eq, hh_eq, h] at hLH_eval ⊢
              omega
            · have hsucc : sp.hs = (sp.hs - 1) + 1 := by omega
              have h1 : (sp.slotStartAff sp.hs).eval k m =
                  (sp.slotStartAff (sp.hs - 1)).eval k m + (sp.slotSizeAff (sp.hs - 1)).eval k m + (h : ℤ) := by
                conv_lhs => rw [hsucc]
                simp only [BandSpec.slotStartAff, show (sp.hs - 1) + 1 = sp.hs by omega, ↓reduceIte, Aff3.eval_aAdd, hh_eq, h]
              have h2 : sp.LHAff.eval k m =
                  (sp.slotStartAff (sp.hs - 1)).eval k m + (sp.slotSizeAff (sp.hs - 1)).eval k m := by
                simp only [BandSpec.LHAff, if_neg (by omega : sp.hs ≠ 0), if_neg htop, Aff3.eval_aAdd]
              omega
          by_cases he : bi = sp.hs
          · subst he; exact hst_hs
          · have hm := hslot_st_mono sp.hs bi (by omega)
            have hs0 := hslot_sz_nonneg sp.hs
            omega
      have hLH_hi : L_H + h + b + 1 ≤ M := by
        by_cases he : sp.hs = sp.nBands
        · have h1 : sp.LHAff.eval k m =
              (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1) := by
            simp only [BandSpec.LHAff, if_neg (by omega : sp.hs ≠ 0), if_pos he, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]
          rw [if_pos he] at hendEq
          omega
        · have h1 := (hLH_vs_slot (sp.nBands - 1) (by omega)).2 (by omega)
          rw [if_neg he] at hendEq
          omega
      -- Define the 9 vertex functions using `bandVal`!
      let Lslot : ℕ → ℕ := fun bi => ((sp.slotStartAff bi).eval k m).toNat
      have hLslot_eq : ∀ bi, (sp.slotStartAff bi).eval k m = (Lslot bi : ℤ) := fun bi => by
        have := hslot_st_ge_b bi; dsimp only [Lslot]; exact (Int.toNat_of_nonneg (by omega)).symm
      let mkFn : ℕ → Fin 3 → Fin 4 → ℕ → (ℕ → ℕ) := fun bi md s p =>
        bandVal p (Lslot bi) (M - 1) (decide (bi = sp.nBands - 1)) sp.m1End md s
      let x1 := mkFn (sp.g1 0) (sp.m1 0) sp.s1 p1
      let y1 := mkFn (sp.g1 1) (sp.m1 1) sp.s1 p1
      let z1 := mkFn (sp.g1 2) (sp.m1 2) sp.s1 p1
      let x2 := mkFn (sp.g2 0) (sp.m2 0) sp.s2 p2
      let y2 := mkFn (sp.g2 1) (sp.m2 1) sp.s2 p2
      let z2 := mkFn (sp.g2 2) (sp.m2 2) sp.s2 p2
      let x3 := mkFn (sp.g3 0) (sp.m3 0) sp.s3 a
      let y3 := mkFn (sp.g3 1) (sp.m3 1) sp.s3 a
      let z3 := mkFn (sp.g3 2) (sp.m3 2) sp.s3 a
      -- Region classifier `reg : ℕ → Fin 12`!
      -- 0 = bot [0, b), 1 = top [M-1-b, M-1), 2 = H [L_H, L_H+h), 3+r = role r in Fin 9 (including M-1 for last band)!
      let lastRoleFin : Fin 12 :=
        match sp.slotRole (sp.nBands - 1) with
        | some r => ⟨3 + r.1, by omega⟩
        | none => 3
      let slotAt : ℕ → Fin 12 := fun v =>
        match (List.range sp.nBands).find? (fun bi =>
          let hi := if bi = sp.nBands - 1 then Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat - 1
                    else Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat
          decide (Lslot bi ≤ v ∧ v < hi)) with
        | some bi =>
          match sp.slotRole bi with
          | some r => ⟨3 + r.1, by omega⟩
          | none => 3
        | none => 3
      let reg : ℕ → Fin 12 := fun v =>
        if v < b then 0
        else if M - 1 - b ≤ v ∧ v < M - 1 then 1
        else if v = M - 1 then lastRoleFin
        else if L_H ≤ v ∧ v < L_H + h then 2
        else slotAt v
      -- Helper: any `v` in band `bi < sp.nBands` (occupied by active role `r`) has `v < M` and `reg v = 3 + r`!
      have hslot_upper : ∀ bi < sp.nBands,
          (if bi = sp.nBands - 1 then (Lslot bi : ℤ) + (sp.slotSizeAff bi).eval k m - 1
           else (Lslot bi : ℤ) + (sp.slotSizeAff bi).eval k m) ≤ (M : ℤ) - 1 - (b : ℤ) := by
        intro bi hbi
        by_cases hl : bi = sp.nBands - 1
        · rw [if_pos hl, hl, ← hLslot_eq]
          split_ifs at hendEq <;> omega
        · rw [if_neg hl, ← hLslot_eq]
          have hm := hslot_st_mono bi (sp.nBands - 1) (by omega)
          split_ifs at hendEq <;> omega
      have hband_ok : ∀ (r : Fin 9) (md : Fin 3) (s : Fin 4) (p : ℕ),
          (p ≠ 0 → sp.roleActive r = true) →
          (sp.roleSizeAff r).eval k m = (p : ℤ) →
          (p % 6 = 2 → 8 ≤ p) → (p % 6 = 3 → 9 ≤ p) →
          (∀ j < p, mkFn (sp.roleSlot r) md s p j < M) ∧
          (∀ j < p, reg (mkFn (sp.roleSlot r) md s p j) = ⟨3 + r.1, by omega⟩) ∧
          (∀ j1 < p, ∀ j2 < p, mkFn (sp.roleSlot r) md s p j1 = mkFn (sp.roleSlot r) md s p j2 → j1 = j2) := by
        intro r md s p hact hp_sz hp2 hp3
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have hrA := hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt, hsr⟩
          have hsz_eq : (sp.slotSizeAff (sp.roleSlot r)).eval k m = (p : ℤ) := by
            simp only [BandSpec.slotSizeAff, hsr, hp_sz]
          have hup := hslot_upper (sp.roleSlot r) hbi_lt
          have hmem := bandVal_mem (L := Lslot (sp.roleSlot r)) (Mm1 := M - 1)
            (isLast := decide (sp.roleSlot r = sp.nBands - 1)) (m1End := sp.m1End) (md := md) (s := s) hp2 hp3 hj
          rcases hmem with ⟨hf, h1, h2⟩ | ⟨ht, h12 | hm1⟩
          · have hne : sp.roleSlot r ≠ sp.nBands - 1 := by simpa using hf
            rw [if_neg hne, hsz_eq] at hup; dsimp only [mkFn]; omega
          · have heq : sp.roleSlot r = sp.nBands - 1 := by simpa using ht
            rw [if_pos heq, hsz_eq] at hup; dsimp only [mkFn]; omega
          · dsimp only [mkFn]; omega
        · intro j hj
          have hrA := hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt, hsr⟩
          have hsz_eq : (sp.slotSizeAff (sp.roleSlot r)).eval k m = (p : ℤ) := by
            simp only [BandSpec.slotSizeAff, hsr, hp_sz]
          have hup := hslot_upper (sp.roleSlot r) hbi_lt
          have hge_b := hslot_st_ge_b (sp.roleSlot r)
          have hLs := hLslot_eq (sp.roleSlot r)
          have hvsH := hLH_vs_slot (sp.roleSlot r) hbi_lt
          have hmem := bandVal_mem (L := Lslot (sp.roleSlot r)) (Mm1 := M - 1)
            (isLast := decide (sp.roleSlot r = sp.nBands - 1)) (m1End := sp.m1End) (md := md) (s := s) hp2 hp3 hj
          let v := mkFn (sp.roleSlot r) md s p j
          have hv_def : v = bandVal p (Lslot (sp.roleSlot r)) (M - 1) (decide (sp.roleSlot r = sp.nBands - 1)) sp.m1End md s j := rfl
          have hslot_hit : ∀ (h1 : Lslot (sp.roleSlot r) ≤ v)
              (h2 : v < if sp.roleSlot r = sp.nBands - 1 then Lslot (sp.roleSlot r) + p - 1 else Lslot (sp.roleSlot r) + p),
              reg v = ⟨3 + r.1, by omega⟩ := fun h1 h2 => by
            have hnotH : ¬ (L_H ≤ v ∧ v < L_H + h) := by
              by_cases hlt : sp.roleSlot r < sp.hs
              · have := hvsH.1 hlt; split_ifs at h2 this <;> omega
              · have := hvsH.2 (by omega); omega
            have hup' : (if sp.roleSlot r = sp.nBands - 1 then (Lslot (sp.roleSlot r) : ℤ) + (p : ℤ) - 1
                else (Lslot (sp.roleSlot r) : ℤ) + (p : ℤ)) ≤ (M : ℤ) - 1 - (b : ℤ) := by rwa [hsz_eq] at hup
            dsimp only [reg]
            rw [if_neg (by omega), if_neg (by split_ifs at h2 hup' <;> omega), if_neg (by split_ifs at h2 hup' <;> omega), if_neg hnotH]
            dsimp only [slotAt]
            have hfind : (List.range sp.nBands).find? (fun bi =>
                let hi := if bi = sp.nBands - 1 then Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat - 1
                          else Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat
                decide (Lslot bi ≤ v ∧ v < hi)) = some (sp.roleSlot r) := by
              cases hfnd : (List.range sp.nBands).find? (fun bi =>
                let hi := if bi = sp.nBands - 1 then Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat - 1
                          else Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat
                decide (Lslot bi ≤ v ∧ v < hi)) with
              | none =>
                have hnone := List.find?_eq_none.mp hfnd (sp.roleSlot r) (List.mem_range.mpr hbi_lt)
                simp only [decide_eq_true_eq, show ((sp.slotSizeAff (sp.roleSlot r)).eval k m).toNat = p by omega] at hnone
                exact absurd ⟨h1, h2⟩ hnone
              | some bi' =>
                have hbi'_in := List.mem_range.mp (List.mem_of_find?_eq_some hfnd)
                have hbi'_p := List.find?_some hfnd; simp only [decide_eq_true_eq] at hbi'_p
                have hbi'_eq : bi' = sp.roleSlot r := by
                  by_contra hneq; rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
                  · have hm := hslot_st_mono bi' (sp.roleSlot r) hlt; have hLs' := hLslot_eq bi'; have hsz' := hslot_sz_nonneg bi'
                    split_ifs at hbi'_p <;> omega
                  · have hm := hslot_st_mono (sp.roleSlot r) bi' hgt; have hLs' := hLslot_eq bi'
                    split_ifs at h2 <;> omega
                rw [hbi'_eq]
            rw [hfind]; dsimp only; rw [hsr]
          rcases hmem with ⟨hf, h1, h2⟩ | ⟨ht, ⟨h1, h2⟩ | hm1⟩
          · have hne : sp.roleSlot r ≠ sp.nBands - 1 := by simpa using hf
            exact hslot_hit h1 (by rw [if_neg hne]; exact h2)
          · have heq : sp.roleSlot r = sp.nBands - 1 := by simpa using ht
            exact hslot_hit h1 (by rw [if_pos heq]; exact h2)
          · have heq : sp.roleSlot r = sp.nBands - 1 := by simpa using ht
            dsimp only [reg]; rw [if_neg (by omega), if_neg (by omega), if_pos hm1]; dsimp only [lastRoleFin]; rw [← heq, hsr]
        · intro j1 h1 j2 h2 heq
          have hrA := hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt, hsr⟩
          have hsz_eq : (sp.slotSizeAff (sp.roleSlot r)).eval k m = (p : ℤ) := by
            simp only [BandSpec.slotSizeAff, hsr, hp_sz]
          have hup := hslot_upper (sp.roleSlot r) hbi_lt
          have hMm1 : Lslot (sp.roleSlot r) + p - 1 ≤ M - 1 := by
            split_ifs at hup <;> omega
          exact bandVal_inj hp2 hp3 hMm1 h1 h2 heq
      -- Unpack `checkTrapezoidBool` on `tpcs`!
      simp only [checkTrapezoidBool, Bool.and_eq_true, List.all_eq_true] at hcheck
      rcases hcheck with ⟨hchk_pcs, hchk_sep⟩
      have hpc_snd : ∀ tp ∈ tpcs,
          0 ≤ tp.2.lo.eval k m ∧ 1 ≤ tp.2.hi.eval k m - tp.2.lo.eval k m ∧
          (tp.2.normSingleton.toAP k m).injectiveOn ∧ (tp.2.normSingleton.toAP k m).absGe h := by
        intro tp htp_mem
        exact checkPieceBool_sound hqlo hqhi hk hlo hhi hh_eq (hchk_pcs tp.2 (List.mem_map.mpr ⟨tp, htp_mem, rfl⟩))
      let apPcs : List (Fin 13 × APPiece) := tpcs.map fun tp => (tp.1, tp.2.normSingleton.toAP k m)
      have hap_sep : (apPcs.map Prod.snd).Pairwise APPiece.separated := by
        have hmap : apPcs.map Prod.snd = (tpcs.map Prod.snd).map (fun s => s.normSingleton.toAP k m) := by
          simp [apPcs, Function.comp]
        rw [hmap]
        exact checkAllPairSepFast_sound_sym hqlo hqhi hk hlo hhi
          (fun s hs => by
            rcases List.mem_map.mp hs with ⟨tp, htm, rfl⟩
            exact ⟨(hpc_snd tp htm).1, (hpc_snd tp htm).2.1⟩) hchk_sep
      have hap_abs : ∀ kp ∈ apPcs, kp.2.absGe h := by
        intro kp hkp
        rcases List.mem_map.mp hkp with ⟨tp, htm, rfl⟩
        exact (hpc_snd tp htm).2.2.2
      have hap_inj : ∀ kp ∈ apPcs, kp.2.injectiveOn := by
        intro kp hkp
        rcases List.mem_map.mp hkp with ⟨tp, htm, rfl⟩
        exact (hpc_snd tp htm).2.2.1
      -- Helper to lift `SymCov` of a sub-list of `tpcs` to `∃ idx : Fin apPcs.length, ...`!
      have hlift : ∀ (kd : Fin 13) (sub : List SymPiece) (j : ℕ) (val : ℤ),
          (∀ s ∈ sub, (kd, s) ∈ tpcs) →
          (∃ s ∈ sub, 0 ≤ s.lo.eval k m ∧ (s.lo.eval k m).toNat ≤ j ∧ j < (s.hi.eval k m).toNat ∧
            val = s.sl * (j : ℤ) + s.off.eval k m) →
          ∃ idx : Fin apPcs.length,
            (apPcs[idx]).1 = kd ∧ (apPcs[idx]).2.lo ≤ j ∧ j < (apPcs[idx]).2.hi ∧
            val = (apPcs[idx]).2.sl * (j : ℤ) + (apPcs[idx]).2.off := by
        intro kd sub j val hsub ⟨s, hsm, h0, hjlo, hjhi, hev⟩
        have hmem_t : (kd, s) ∈ tpcs := hsub s hsm
        rcases List.mem_iff_getElem.mp hmem_t with ⟨i, hi_lt, hget⟩
        have hbn := hpc_snd (kd, s) hmem_t
        have hnorm := SymPiece.normSingleton_eval hbn.1 hbn.2.1 hjlo hjhi
        refine ⟨⟨i, by simp [apPcs, hi_lt]⟩, ?_, ?_, ?_, ?_⟩
        · simp [apPcs, hget]
        · simp [apPcs, hget, SymPiece.toAP, hnorm.2.1, hjlo]
        · simp [apPcs, hget, SymPiece.toAP, hnorm.2.2, hjhi]
        · simp only [apPcs, List.getElem_map, Fin.getElem_fin, hget, SymPiece.toAP]
          rw [hev, hnorm.1]
      -- Apply `hasStateU_of_bandData`!
      have hb0 := hband_ok 0 (sp.m1 0) sp.s1 p1 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use1; exact absurd (hu1_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp1_eq]) hp1_2 hp1_3
      have hb1 := hband_ok 1 (sp.m1 1) sp.s1 p1 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use1; exact absurd (hu1_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp1_eq]) hp1_2 hp1_3
      have hb2 := hband_ok 2 (sp.m1 2) sp.s1 p1 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use1; exact absurd (hu1_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp1_eq]) hp1_2 hp1_3
      have hb3 := hband_ok 3 (sp.m2 0) sp.s2 p2 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use2; exact absurd (hu2_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp2_eq]) hp2_2 hp2_3
      have hb4 := hband_ok 4 (sp.m2 1) sp.s2 p2 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use2; exact absurd (hu2_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp2_eq]) hp2_2 hp2_3
      have hb5 := hband_ok 5 (sp.m2 2) sp.s2 p2 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use2; exact absurd (hu2_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp2_eq]) hp2_2 hp2_3
      have hb6 := hband_ok 6 (sp.m3 0) sp.s3 a (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use3; exact absurd (hu3_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, ha_eq]) ha_2 ha_3
      have hb7 := hband_ok 7 (sp.m3 1) sp.s3 a (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use3; exact absurd (hu3_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, ha_eq]) ha_2 ha_3
      have hb8 := hband_ok 8 (sp.m3 2) sp.s3 a (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use3; exact absurd (hu3_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, ha_eq]) ha_2 ha_3
      refine hasStateU_of_bandData hG a p1 p2 L_H x1 y1 z1 x2 y2 z2 x3 y3 z3
        hLH_lo hLH_hi reg
        (fun i hi => by dsimp only [reg]; rw [if_pos hi])
        (fun i hi => by dsimp only [reg]; rw [if_neg (by omega), if_pos (by omega)])
        (fun u hu => by dsimp only [reg]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])
        hb0.1 hb0.2.1 hb0.2.2 hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2
        hb3.1 hb3.2.1 hb3.2.2 hb4.1 hb4.2.1 hb4.2.2 hb5.1 hb5.2.1 hb5.2.2
        hb6.1 hb6.2.1 hb6.2.2 hb7.1 hb7.2.1 hb7.2.2 hb8.1 hb8.2.1 hb8.2.2
        apPcs hap_sep hap_abs hap_inj ?_
      -- Prove `hcov` by unpacking `buildTaggedPcs` for kinds 0..4 (g1), 5..9 (g2), 10..12 (g3)!
      intro kind j h1k h2k h3k
      simp only [BandSpec.buildTaggedPcs] at htp
      have hMm1_eq : (aSub sp.MAff (aC 1)).eval k m = ((M - 1 : ℕ) : ℤ) := by
        rw [Aff3.eval_aSub, Aff3.eval_aC, hMAff]; omega
      have hMm2_eq : (aSub sp.MAff (aC 2)).eval k m = (M : ℤ) - 2 := by
        rw [Aff3.eval_aSub, Aff3.eval_aC, hMAff]
      -- Split on the 3 monadic group options!
      generalize hg1 : (if !sp.use1 then some [] else _) = g1Opt at htp
      generalize hg2 : (if !sp.use2 then some [] else _) = g2Opt at htp
      generalize hg3 : (if !sp.use3 then some [] else _) = g3Opt at htp
      cases g1Opt with
      | none => cases htp
      | some p1s =>
        cases g2Opt with
        | none => cases htp
        | some p2s =>
          cases g3Opt with
          | none => cases htp
          | some p3s =>
            cases htp
            rcases kind with ⟨kv, hkv⟩
            dsimp only at h1k h2k h3k
            by_cases hk1 : kv < 5
            · have hj : j < p1 := h1k hk1
              have hu1t : sp.use1 = true := by cases h : sp.use1; exact absurd (hu1_zero h) (by omega); rfl
              simp only [hu1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hg1
              rcases hg1 with ⟨px1, hx1, py1, hy1, pz1, hz1, pd1, hd1, pd2, hd2, pd3, hd3, pd4, hd4, hret⟩; cases hret
              have hcx1 := symBandAff_cov hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 0)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hx1
              have hcy1 := symBandAff_cov hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 1)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hy1
              have hcz1 := symBandAff_cov hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 2)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hz1
              have hci1 : SymCov [⟨aC 0, sp.p1Aff, 1, aC 0⟩] k m p1 (fun i => (i : ℤ)) := fun i hi =>
                ⟨⟨aC 0, sp.p1Aff, 1, aC 0⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by simp [Aff3.eval_aC]⟩
              have hct1 : SymCov [⟨aC 0, sp.p1Aff, -1, aSub sp.MAff (aC 2)⟩] k m p1 (fun i => ((M - 2 - i : ℕ) : ℤ)) := fun i hi =>
                ⟨⟨aC 0, sp.p1Aff, -1, aSub sp.MAff (aC 2)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by dsimp only; rw [hMm2_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
              match kv with
              | 0 =>
                exact hlift ⟨0, hkv⟩ [⟨aC 0, sp.p1Aff, -2, aSub sp.MAff (aC 2)⟩] j _
                  (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; simp)
                  ⟨⟨aC 0, sp.p1Aff, -2, aSub sp.MAff (aC 2)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega,
                    by dsimp only; simp only [bandArcDiff, hMm2_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
              | 1 => exact hlift ⟨1, hkv⟩ pd1 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx1 hct1 hd1 j hj)
              | 2 => exact hlift ⟨2, hkv⟩ pd2 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy1 hcx1 hd2 j hj)
              | 3 => exact hlift ⟨3, hkv⟩ pd3 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz1 hcy1 hd3 j hj)
              | 4 => exact hlift ⟨4, hkv⟩ pd4 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hci1 hcz1 hd4 j hj)
              | n + 5 => omega
            · by_cases hk2 : kv < 10
              · have hj : j < p2 := h2k (by omega) hk2
                have hu2t : sp.use2 = true := by cases h : sp.use2; exact absurd (hu2_zero h) (by omega); rfl
                simp only [hu2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hg2
                rcases hg2 with ⟨px2, hx2, py2, hy2, pz2, hz2, pd6, hd6, pd7, hd7, pd8, hd8, pd9, hd9, hret⟩; cases hret
                have hcx2 := symBandAff_cov hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 0)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hx2
                have hcy2 := symBandAff_cov hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 1)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hy2
                have hcz2 := symBandAff_cov hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 2)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hz2
                have hci2 : SymCov [⟨aC 0, sp.p2Aff, 1, sp.p1Aff⟩] k m p2 (fun i => ((p1 + i : ℕ) : ℤ)) := fun i hi =>
                  ⟨⟨aC 0, sp.p2Aff, 1, sp.p1Aff⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [hp1_eq]; omega⟩
                have hct2 : SymCov [⟨aC 0, sp.p2Aff, -1, aSub (aSub sp.MAff (aC 2)) sp.p1Aff⟩] k m p2 (fun i => ((M - 2 - (p1 + i) : ℕ) : ℤ)) := fun i hi =>
                  ⟨⟨aC 0, sp.p2Aff, -1, aSub (aSub sp.MAff (aC 2)) sp.p1Aff⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [Aff3.eval_aSub, hMm2_eq, hp1_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
                match kv with
                | 5 =>
                  exact hlift ⟨5, hkv⟩ [⟨aC 0, sp.p2Aff, -2, aSub (aSub sp.MAff (aC 2)) (aSc 2 sp.p1Aff)⟩] j _
                    (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; simp)
                    ⟨⟨aC 0, sp.p2Aff, -2, aSub (aSub sp.MAff (aC 2)) (aSc 2 sp.p1Aff)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega,
                      by dsimp only; simp only [bandArcDiff, Aff3.eval_aSub, Aff3.eval_aSc, hMm2_eq, hp1_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
                | 6 => exact hlift ⟨6, hkv⟩ pd6 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx2 hct2 hd6 j hj)
                | 7 => exact hlift ⟨7, hkv⟩ pd7 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy2 hcx2 hd7 j hj)
                | 8 => exact hlift ⟨8, hkv⟩ pd8 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz2 hcy2 hd8 j hj)
                | 9 => exact hlift ⟨9, hkv⟩ pd9 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hci2 hcz2 hd9 j hj)
                | 0 | 1 | 2 | 3 | 4 | n + 10 => omega
              · have hj : j < a := h3k (by omega)
                have hu3t : sp.use3 = true := by cases h : sp.use3; exact absurd (hu3_zero h) (by omega); rfl
                simp only [hu3t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hg3
                rcases hg3 with ⟨px3, hx3, py3, hy3, pz3, hz3, pd10, hd10, pd11, hd11, pd12, hd12, hret⟩; cases hret
                have hcx3 := symBandAff_cov hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 0)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hx3
                have hcy3 := symBandAff_cov hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 1)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hy3
                have hcz3 := symBandAff_cov hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 2)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hz3
                match kv with
                | 10 => exact hlift ⟨10, hkv⟩ pd10 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy3 hcx3 hd10 j hj)
                | 11 => exact hlift ⟨11, hkv⟩ pd11 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz3 hcy3 hd11 j hj)
                | 12 => exact hlift ⟨12, hkv⟩ pd12 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx3 hcz3 hd12 j hj)
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | n + 13 => omega
  · rw [if_neg hpre] at hcheck; cases hcheck
-- ============================================================================
-- COMPACT STAGE 3.6: 0D BandSpec via Direct Reduction to `BandSpec` (1.5 KiB!)
-- Replaces 55.5 KiB `hp_stage3_0d.lean` with ZERO duplicated proof!
-- ============================================================================

structure BandSpec0D where
  a     : ℕ
  p1    : ℕ
  p2    : ℕ
  h     : ℕ
  tplId : ℕ
  hs    : ℕ
  m1End : Bool
  s1    : ℕ
  s2    : ℕ
  s3    : ℕ

def getTpl0D (id : ℕ) : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  match id with
  | 0  => (6, (0, 1, 5), (2, 4, 3), (0, 0, 0), (0, 2, 1), (0, 2, 1), (0, 0, 0))
  | 1  => (6, (0, 4, 5), (1, 3, 2), (0, 0, 0), (0, 2, 1), (2, 0, 1), (0, 0, 0))
  | 2  => (9, (1, 6, 7), (2, 5, 4), (3, 0, 8), (0, 2, 1), (2, 0, 1), (0, 2, 1))
  | 3  => (9, (1, 2, 8), (3, 6, 4), (0, 5, 7), (0, 2, 1), (0, 2, 1), (0, 2, 1))
  | 4  => (6, (3, 2, 5), (0, 0, 0), (4, 0, 1), (2, 0, 1), (0, 0, 0), (0, 2, 1))
  | 5  => (6, (2, 1, 5), (0, 0, 0), (0, 3, 4), (0, 2, 1), (0, 0, 0), (0, 2, 1))
  | 6  => (6, (1, 5, 4), (0, 0, 0), (2, 3, 0), (0, 2, 1), (0, 0, 0), (0, 2, 1))
  | 7  => (6, (1, 5, 4), (0, 0, 0), (0, 2, 3), (0, 2, 1), (0, 0, 0), (0, 2, 1))
  | 8  => (6, (1, 3, 2), (0, 0, 0), (0, 4, 5), (0, 2, 1), (0, 0, 0), (0, 2, 1))
  | 9  => (6, (0, 3, 4), (0, 0, 0), (1, 5, 2), (0, 2, 1), (0, 0, 0), (0, 2, 1))
  | 10 => (6, (1, 3, 5), (2, 0, 4), (0, 0, 0), (0, 2, 1), (0, 2, 1), (0, 0, 0))
  | 11 => (6, (0, 5, 1), (3, 2, 4), (0, 0, 0), (2, 0, 1), (0, 2, 1), (0, 0, 0))
  | 12 => (6, (0, 1, 5), (3, 2, 4), (0, 0, 0), (0, 2, 1), (0, 2, 1), (0, 0, 0))
  | 13 => (6, (3, 2, 4), (0, 0, 0), (0, 1, 5), (2, 0, 1), (0, 0, 0), (0, 2, 1))
  | 14 => (9, (0, 7, 2), (5, 4, 6), (1, 3, 8), (2, 0, 1), (0, 2, 1), (0, 2, 1))
  | 15 => (6, (0, 2, 3), (0, 0, 0), (1, 5, 4), (0, 2, 1), (0, 0, 0), (0, 2, 1))
  | 16 => (6, (2, 3, 5), (0, 0, 0), (0, 4, 1), (0, 2, 1), (0, 0, 0), (2, 0, 1))
  | 17 => (9, (2, 5, 7), (3, 1, 6), (8, 4, 0), (0, 2, 1), (0, 2, 1), (0, 2, 1))
  | 18 => (6, (0, 5, 3), (0, 0, 0), (1, 2, 4), (2, 0, 1), (0, 0, 0), (0, 2, 1))
  | _ => (9, (0, 7, 8), (2, 5, 3), (4, 1, 6), (0, 2, 1), (2, 0, 1), (0, 2, 1))
def f3N (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ := fun i => match i.1 with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
def toF3' : ℕ → Fin 3 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
def toF4' : ℕ → Fin 4 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
def f3F (t : ℕ × ℕ × ℕ) : Fin 3 → Fin 3 := fun i => match i.1 with | 0 => toF3' t.1 | 1 => toF3' t.2.1 | _ => toF3' t.2.2

def BandSpec0D.toBS (sp : BandSpec0D) : BandSpec :=
  let (nB, g1, g2, g3, m1, m2, m3) := getTpl0D sp.tplId
  { aAff := aC sp.a, p1Aff := aC sp.p1, p2Aff := aC sp.p2, hAff := aC sp.h,
    ra6 := sp.a % 6, ra12 := sp.a % 12, rp1_6 := sp.p1 % 6, rp1_12 := sp.p1 % 12,
    rp2_6 := sp.p2 % 6, rp2_12 := sp.p2 % 12,
    nBands := nB, hs := sp.hs, m1End := sp.m1End,
    g1 := f3N g1, g2 := f3N g2, g3 := f3N g3,
    m1 := f3F m1, m2 := f3F m2, m3 := f3F m3,
    s1 := toF4' sp.s1, s2 := toF4' sp.s2, s3 := toF4' sp.s3,
    kmin := 0, plo := 0, qlo := 1, dlo := 0, phi := 0, qhi := 1, dhi := 0 }

def checkBandSpec0D (sp : BandSpec0D) : Bool := checkBandSpec sp.toBS

lemma hasStateU_of_checkBandSpec0D (sp : BandSpec0D) (hchk : checkBandSpec0D sp = true)
    {ks_H : List ℕ} (hG : HasCycleGDL ks_H) (hHsum : ks_H.sum = sp.h) :
    HasStateU (ks_H ++ List.replicate sp.a 3) (List.replicate (sp.p1 + sp.p2) 5) :=
  hasStateU_of_checkBandSpec sp.toBS hchk hG 0 0 sp.a sp.p1 sp.p2
    (by simp [BandSpec0D.toBS]) (by simp [BandSpec0D.toBS]) (by simp [BandSpec0D.toBS])
    (by simp [BandSpec0D.toBS, Aff3.eval_aC]) (by simp [BandSpec0D.toBS, Aff3.eval_aC])
    (by simp [BandSpec0D.toBS, Aff3.eval_aC]) (by simp [BandSpec0D.toBS, Aff3.eval_aC, hHsum])
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

-- ============================================================================
-- STAGE 4: Unified Reflective Dispatch (Infinite Chains + Nat-Bitmask Finite Box)
--          + Small n*C_3 / C_4+n*C_3 Solvers + Master Conjecture Proof
-- ZERO double-quote characters! ZERO native_decide! Pure kernel decide!
-- ============================================================================

/-! ### 4.1. Binary-Trie Lookup (`BTree`) & Repeated-Squaring AP Bitmask (`apMask`) -/

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → ℕ → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ + 1 => none
  | .node l r, n => if n % 2 = 0 then l.get? (n / 2) else r.get? (n / 2)

def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .nil => true
  | .leaf a => p a
  | .node l r => l.all p && r.all p

lemma BTree.all_get? {α : Type} {t : BTree α} {p : α → Bool} (h : t.all p = true)
    {n : ℕ} {a : α} (hg : t.get? n = some a) : p a = true := by
  induction t generalizing n with
  | nil => simp [BTree.get?] at hg
  | leaf x =>
    cases n with
    | zero => simp [BTree.get?] at hg; subst hg; simpa [BTree.all] using h
    | succ _ => simp [BTree.get?] at hg
  | node l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at h
    simp only [BTree.get?] at hg
    split_ifs at hg with hev
    · exact ihl h.1 hg
    · exact ihr h.2 hg

/-- Unified target for odd-core cases: `c = 1` is `t3 * C_3 + odd5`, `c = 2` is `C_4 + t3 * C_3 + odd5`. -/
def CoreGoal (c t3 : ℕ) (odd5 : List ℕ) : Prop :=
  if c = 1 then HasCycleGDL (List.replicate t3 3 ++ odd5)
  else HasCycleGDL (4 :: (List.replicate t3 3 ++ odd5))

/-- Valid `H`-size predicate for Case 1 (`h = 0` or `h = 3*sh, sh ≥ 2`) and Case 2 (`h = 4 + 3*sh`). -/
def validH (c : ℕ) (h : ℤ) : Bool :=
  if c == 1 then decide (h = 0) || (decide (6 ≤ h) && decide (h % 3 = 0))
  else decide (4 ≤ h) && decide ((h - 4) % 3 = 0)

lemma hasCycleGDL_of_validH
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {c : ℕ} (hc : c = 1 ∨ c = 2) {h : ℕ} (hv : validH c (h : ℤ) = true) :
    ∃ ks_H : List ℕ, HasCycleGDL ks_H ∧ (∀ L ∈ ks_H, 2 ≤ L) ∧ ks_H.sum = h ∧
      (∀ a, (if c = 1 then List.replicate (h / 3 + a) 3 else 4 :: List.replicate ((h - 4) / 3 + a) 3) =
            ks_H ++ List.replicate a 3) := by
  rcases hc with rfl | rfl
  · simp only [validH, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    refine ⟨List.replicate (h / 3) 3, ?_, ?_, ?_, ?_⟩
    · rcases hv with h0 | ⟨h6, hm⟩
      · have : h / 3 = 0 := by omega
        rw [this, List.replicate_zero]; exact hasCycleGDL_nil
      · exact hC1 (h / 3) (by omega)
    · intro L hL; rw [(List.mem_replicate.mp hL).2]; omega
    · simp only [List.sum_replicate, smul_eq_mul]; omega
    · intro a; simp only [↓reduceIte, List.replicate_add]
  · simp only [validH, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    refine ⟨4 :: List.replicate ((h - 4) / 3) 3, ?_, ?_, ?_, ?_⟩
    · by_cases h0 : (h - 4) / 3 = 0
      · rw [h0, List.replicate_zero]; exact h4
      · exact hC2 ((h - 4) / 3) (by omega)
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · omega
      · rw [(List.mem_replicate.mp hL').2]; omega
    · simp only [List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
    · intro a; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.cons_append, List.replicate_add]

/-- Structural residue-invariance check for `BandSpec` (holds for ALL 1,919 core + helper specs!). -/
def BandSpec.resOk (sp : BandSpec) : Bool :=
  decide (sp.p1Aff.c2 = 0) && decide (sp.p2Aff.c2 = 0) &&
  (!sp.use3 || (decide (sp.aAff.c0 % 6 = (sp.ra6 : ℤ)) && decide (sp.aAff.c1 % 6 = 0) && decide (sp.aAff.c2 % 6 = 0) &&
    ((decide (sp.ra6 ≠ 2) && decide (sp.ra6 ≠ 3)) ||
     (decide (sp.aAff.c0 % 12 = (sp.ra12 : ℤ)) && decide (sp.aAff.c1 % 12 = 0) && decide (sp.aAff.c2 % 12 = 0))))) &&
  (!sp.use1 || (decide (sp.p1Aff.c0 % 6 = (sp.rp1_6 : ℤ)) && decide (sp.p1Aff.c1 % 6 = 0) &&
    ((decide (sp.rp1_6 ≠ 2) && decide (sp.rp1_6 ≠ 3)) ||
     (decide (sp.p1Aff.c0 % 12 = (sp.rp1_12 : ℤ)) && decide (sp.p1Aff.c1 % 12 = 0))))) &&
  (!sp.use2 || (decide (sp.p2Aff.c0 % 6 = (sp.rp2_6 : ℤ)) && decide (sp.p2Aff.c1 % 6 = 0) &&
    ((decide (sp.rp2_6 ≠ 2) && decide (sp.rp2_6 ≠ 3)) ||
     (decide (sp.p2Aff.c0 % 12 = (sp.rp2_12 : ℤ)) && decide (sp.p2Aff.c1 % 12 = 0)))))

def checkBandSpecFull (sp : BandSpec) : Bool :=
  checkBandSpec sp && sp.resOk

private lemma mod_of_aff3 {L : Aff3} {k m : ℤ} {v d r : ℕ} (hd : 0 < d)
    (heq : L.eval k m = (v : ℤ))
    (h0 : L.c0 % (d : ℤ) = (r : ℤ)) (h1 : L.c1 % (d : ℤ) = 0) (h2 : L.c2 % (d : ℤ) = 0) :
    v % d = r := by
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hrlt : (r : ℤ) < (d : ℤ) := by rw [← h0]; exact Int.emod_lt_of_pos L.c0 (by omega)
  have h1d : (d : ℤ) ∣ L.c1 := Int.dvd_of_emod_eq_zero h1
  have h2d : (d : ℤ) ∣ L.c2 := Int.dvd_of_emod_eq_zero h2
  rcases h1d with ⟨q1, hq1⟩; rcases h2d with ⟨q2, hq2⟩
  have hv : (v : ℤ) = L.c0 + (d : ℤ) * (q1 * k + q2 * m) := by
    rw [← heq]; simp only [Aff3.eval, hq1, hq2]; ring
  have hmod : (v : ℤ) % (d : ℤ) = (r : ℤ) := by
    rw [hv, Int.add_mul_emod_self_left, h0]
  have hnat : ((v % d : ℕ) : ℤ) = (v : ℤ) % (d : ℤ) := Int.natCast_emod v d
  omega

/-- Universal `BandSpec` solver: turns ANY verified `BandSpec` at `(k, m)` directly into `CoreGoal c t3 odd5`! -/
lemma solve_of_bandSpec
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    (sp : BandSpec) (hchk : checkBandSpecFull sp = true)
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (k m : ℤ)
    (hk : sp.kmin ≤ k)
    (hlo : sp.plo * k + sp.dlo ≤ sp.qlo * m)
    (hhi : sp.qhi * m ≤ sp.phi * k + sp.dhi)
    (hr_eq : sp.p1Aff.eval k m + sp.p2Aff.eval k m = (odd5.length : ℤ))
    (ht3_eq : 3 * sp.aAff.eval k m + sp.hAff.eval k m = 3 * (t3 : ℤ) + (if c = 1 then 0 else 4))
    (hH_ok : validH c (sp.hAff.eval k m) = true) :
    CoreGoal c t3 odd5 := by
  simp only [checkBandSpecFull, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hbs, hres⟩
  have hpre : sp.preOk = true := by
    simp only [checkBandSpec] at hbs; split_ifs at hbs with hp; exact hp
  have hsizes : 0 < sp.qlo ∧ 0 < sp.qhi ∧
      linGeBool sp.aAff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true ∧
      linGeBool sp.p1Aff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true ∧
      linGeBool sp.p2Aff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true ∧
      linGeBool sp.hAff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true := by
    simp only [BandSpec.preOk, Bool.and_eq_true, decide_eq_true_eq] at hpre
    exact ⟨hpre.1.2.1.1.1.1.1.1.1.1, hpre.1.2.1.1.1.1.1.1.1.2, hpre.1.2.1.1.1.1.1.1.2,
           hpre.1.2.1.1.1.1.1.2, hpre.1.2.1.1.1.1.2, hpre.1.2.1.1.1.2⟩
  rcases hsizes with ⟨hqlo, hqhi, ha0b, hp10b, hp20b, hh0b⟩
  have ha0 := linGeBool_sound hqlo hqhi hk hlo hhi ha0b
  have hp10 := linGeBool_sound hqlo hqhi hk hlo hhi hp10b
  have hp20 := linGeBool_sound hqlo hqhi hk hlo hhi hp20b
  have hh0 := linGeBool_sound hqlo hqhi hk hlo hhi hh0b
  let a := (sp.aAff.eval k m).toNat
  let p1 := (sp.p1Aff.eval k m).toNat
  let p2 := (sp.p2Aff.eval k m).toNat
  let h := (sp.hAff.eval k m).toNat
  have ha_eq : sp.aAff.eval k m = (a : ℤ) := (Int.toNat_of_nonneg ha0).symm
  have hp1_eq : sp.p1Aff.eval k m = (p1 : ℤ) := (Int.toNat_of_nonneg hp10).symm
  have hp2_eq : sp.p2Aff.eval k m = (p2 : ℤ) := (Int.toNat_of_nonneg hp20).symm
  have hh_eq : sp.hAff.eval k m = (h : ℤ) := (Int.toNat_of_nonneg hh0).symm
  rw [hh_eq] at hH_ok
  rcases hasCycleGDL_of_validH h4 hC1 hC2 hc hH_ok with ⟨ks_H, hG, _, hHsum, hHcat⟩
  simp only [BandSpec.resOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hres
  rcases hres with ⟨⟨⟨⟨hp1c2, hp2c2⟩, hru3⟩, hru1⟩, hru2⟩
  have ha_nz : a ≠ 0 → sp.use3 = true := fun hne => by
    cases hu : sp.use3
    · simp only [BandSpec.use3, bne_eq_false_iff_eq] at hu; rw [hu, Aff3.eval_aC] at ha_eq; omega
    · rfl
  have hp1_nz : p1 ≠ 0 → sp.use1 = true := fun hne => by
    cases hu : sp.use1
    · simp only [BandSpec.use1, bne_eq_false_iff_eq] at hu; rw [hu, Aff3.eval_aC] at hp1_eq; omega
    · rfl
  have hp2_nz : p2 ≠ 0 → sp.use2 = true := fun hne => by
    cases hu : sp.use2
    · simp only [BandSpec.use2, bne_eq_false_iff_eq] at hu; rw [hu, Aff3.eval_aC] at hp2_eq; omega
    · rfl
  have hU := hasStateU_of_checkBandSpec sp hbs hG k m a p1 p2 hk hlo hhi ha_eq hp1_eq hp2_eq (by rw [hHsum]; exact hh_eq)
    (fun hne => by
      rcases hru3 with hf | ⟨⟨⟨h0, h1⟩, h2⟩, _⟩; · rw [ha_nz hne] at hf; cases hf
      exact mod_of_aff3 (d := 6) (by omega) ha_eq h0 h1 h2)
    (fun hne h23 => by
      rcases hru3 with hf | ⟨⟨⟨h0, h1⟩, h2⟩, ⟨hne2, hne3⟩ | ⟨⟨h0', h1'⟩, h2'⟩⟩
      · rw [ha_nz hne] at hf; cases hf
      · have hm6 := mod_of_aff3 (d := 6) (by omega) ha_eq h0 h1 h2; omega
      · exact mod_of_aff3 (d := 12) (by omega) ha_eq h0' h1' h2')
    (fun hne => by
      rcases hru1 with hf | ⟨⟨h0, h1⟩, _⟩; · rw [hp1_nz hne] at hf; cases hf
      exact mod_of_aff3 (d := 6) (by omega) hp1_eq h0 h1 (by rw [hp1c2]; rfl))
    (fun hne h23 => by
      rcases hru1 with hf | ⟨⟨h0, h1⟩, ⟨hne2, hne3⟩ | ⟨h0', h1'⟩⟩
      · rw [hp1_nz hne] at hf; cases hf
      · have hm6 := mod_of_aff3 (d := 6) (by omega) hp1_eq h0 h1 (by rw [hp1c2]; rfl); omega
      · exact mod_of_aff3 (d := 12) (by omega) hp1_eq h0' h1' (by rw [hp1c2]; rfl))
    (fun hne => by
      rcases hru2 with hf | ⟨⟨h0, h1⟩, _⟩; · rw [hp2_nz hne] at hf; cases hf
      exact mod_of_aff3 (d := 6) (by omega) hp2_eq h0 h1 (by rw [hp2c2]; rfl))
    (fun hne h23 => by
      rcases hru2 with hf | ⟨⟨h0, h1⟩, ⟨hne2, hne3⟩ | ⟨h0', h1'⟩⟩
      · rw [hp2_nz hne] at hf; cases hf
      · have hm6 := mod_of_aff3 (d := 6) (by omega) hp2_eq h0 h1 (by rw [hp2c2]; rfl); omega
      · exact mod_of_aff3 (d := 12) (by omega) hp2_eq h0' h1' (by rw [hp2c2]; rfl))
  have hlen : p1 + p2 = odd5.length := by omega
  rw [hlen] at hU
  have hGDL := lengthen_odds5 hodd hU
  have ht3_cat : (if c = 1 then List.replicate t3 3 else 4 :: List.replicate t3 3) = ks_H ++ List.replicate a 3 := by
    have h1 := hHcat a
    rcases hc with rfl | rfl
    · simp only [↓reduceIte] at h1 ht3_eq ⊢
      have : h / 3 + a = t3 := by omega
      rwa [← this]
    · simp only [validH, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hH_ok
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h1 ht3_eq ⊢
      have : (h - 4) / 3 + a = t3 := by omega
      rwa [← this]
  unfold CoreGoal
  rcases hc with rfl | rfl
  · simp only [↓reduceIte] at ht3_cat ⊢; rwa [ht3_cat]
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at ht3_cat ⊢
    rw [← List.cons_append, ht3_cat]; exact hGDL

/-- Universal `BandSpec0D` solver: turns ANY verified `BandSpec0D` into `CoreGoal c t3 odd5`! -/
lemma solve_of_bandSpec0D
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    (sp : BandSpec0D) (hchk : checkBandSpec0D sp = true)
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hr_eq : sp.p1 + sp.p2 = odd5.length)
    (hH_ok : validH c (sp.h : ℤ) = true)
    (ht3_eq : 3 * sp.a + sp.h = 3 * t3 + (if c = 1 then 0 else 4)) :
    CoreGoal c t3 odd5 := by
  rcases hasCycleGDL_of_validH h4 hC1 hC2 hc hH_ok with ⟨ks_H, hG, _, hHsum, hHcat⟩
  have hU := hasStateU_of_checkBandSpec0D sp hchk hG hHsum
  rw [hr_eq] at hU
  have hGDL := lengthen_odds5 hodd hU
  have ht3_cat : (if c = 1 then List.replicate t3 3 else 4 :: List.replicate t3 3) = ks_H ++ List.replicate sp.a 3 := by
    have h1 := hHcat sp.a
    rcases hc with rfl | rfl
    · simp only [↓reduceIte] at h1 ht3_eq ⊢
      have : sp.h / 3 + sp.a = t3 := by omega
      rwa [← this]
    · simp only [validH, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hH_ok
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h1 ht3_eq ⊢
      have : (sp.h - 4) / 3 + sp.a = t3 := by omega
      rwa [← this]
  unfold CoreGoal
  rcases hc with rfl | rfl
  · simp only [↓reduceIte] at ht3_cat ⊢; rwa [ht3_cat]
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at ht3_cat ⊢
    rw [← List.cons_append, ht3_cat]; exact hGDL

/-- One link in an infinite interval chain (indexing `coreTree`). -/
structure InfLink where
  coreIdx : ℕ
  ck1 : ℤ
  ck0 : ℤ
  cm1 : ℤ
  cm0 : ℤ

def linkQBounds (sp : BandSpec) (lk : InfLink) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  let aL := sp.plo * lk.ck1
  let bL := sp.plo * lk.ck0 + sp.dlo - sp.qlo * lk.cm0
  let dL := sp.qlo * lk.cm1
  let aU := sp.phi * lk.ck1
  let bU := sp.phi * lk.ck0 + sp.dhi - sp.qhi * lk.cm0
  let dU := sp.qhi * lk.cm1
  ((aL, bL, dL), (aU, bU, dU))

def noGapInf (aU bU dU aL bL dL kInf : ℤ) : Bool :=
  let sl := aU * dL - aL * dU
  let c0 := (bU + 1) * dL - (bL + dL - 1) * dU
  decide (0 < dU) && decide (0 < dL) && decide (0 ≤ sl) && decide (0 ≤ sl * kInf + c0)

def cdivZ (a d : ℤ) : ℤ := (a + d - 1) / d

def noGapRange (aU bU dU aL bL dL : ℤ) (k0 cnt : ℕ) : Bool :=
  decide (0 < dU) && decide (0 < dL) &&
  (List.range cnt).all fun dk =>
    let k : ℤ := (k0 + dk : ℕ)
    decide (cdivZ (aL * k + bL) dL ≤ (aU * k + bU) / dU + 1)

private lemma noGapInf_sound {aU bU dU aL bL dL k0 k q : ℤ}
    (hk : k0 ≤ k) (hinf : noGapInf aU bU dU aL bL dL k0 = true)
    (hq_gt : aU * k + bU < dU * q) : aL * k + bL ≤ dL * q := by
  simp only [noGapInf, Bool.and_eq_true, decide_eq_true_eq] at hinf
  rcases hinf with ⟨⟨⟨hdU, hdL⟩, hsl⟩, hc0⟩
  have hmul : k0 * (aU * dL - aL * dU) ≤ k * (aU * dL - aL * dU) :=
    Int.mul_le_mul_of_nonneg_right hk hsl
  have h1 : (aU * k + bU + 1) * dL ≥ (aL * k + bL + dL - 1) * dU := by nlinarith
  have h2 : aU * k + bU + 1 ≤ dU * q := by omega
  have h3 : (aU * k + bU + 1) * dL ≤ (dU * q) * dL := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  nlinarith

private lemma noGap_sound {aU bU dU aL bL dL : ℤ} {k0 cnt : ℕ} {k q : ℤ}
    (hk : (k0 : ℤ) ≤ k)
    (hinf : noGapInf aU bU dU aL bL dL ((k0 + cnt : ℕ) : ℤ) = true)
    (hrng : noGapRange aU bU dU aL bL dL k0 cnt = true)
    (hq_gt : aU * k + bU < dU * q) :
    aL * k + bL ≤ dL * q := by
  simp only [noGapInf, Bool.and_eq_true, decide_eq_true_eq] at hinf
  rcases hinf with ⟨⟨⟨hdU, hdL⟩, hsl⟩, hc0⟩
  by_cases hbig : ((k0 + cnt : ℕ) : ℤ) ≤ k
  · have hmul : ((k0 + cnt : ℕ) : ℤ) * (aU * dL - aL * dU) ≤ k * (aU * dL - aL * dU) :=
      Int.mul_le_mul_of_nonneg_right hbig hsl
    have h1 : (aU * k + bU + 1) * dL ≥ (aL * k + bL + dL - 1) * dU := by nlinarith
    have h2 : aU * k + bU + 1 ≤ dU * q := by omega
    have h3 : (aU * k + bU + 1) * dL ≤ (dU * q) * dL := Int.mul_le_mul_of_nonneg_right h2 (by omega)
    nlinarith
  · simp only [noGapRange, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrng
    let dk : ℕ := (k - (k0 : ℤ)).toNat
    have hdk : dk < cnt := by omega
    have hk_eq : ((k0 + dk : ℕ) : ℤ) = k := by omega
    have hr := hrng.2 dk (List.mem_range.mpr hdk)
    rw [hk_eq] at hr
    have hq_ge : (aU * k + bU) / dU + 1 ≤ q := by
      have hdiv := Int.mul_ediv_add_emod (aU * k + bU) dU
      have hmod0 := Int.emod_nonneg (aU * k + bU) (b := dU) (by omega)
      by_contra hlt; push Not at hlt
      have hle : q ≤ (aU * k + bU) / dU := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ dU)
      linarith
    have hceil : aL * k + bL ≤ dL * cdivZ (aL * k + bL) dL := by
      unfold cdivZ
      have hdiv := Int.mul_ediv_add_emod (aL * k + bL + dL - 1) dL
      have hmod := Int.emod_lt_of_pos (aL * k + bL + dL - 1) hdL
      nlinarith
    have hmul : dL * cdivZ (aL * k + bL) dL ≤ dL * q :=
      Int.mul_le_mul_of_nonneg_left (le_trans hr hq_ge) (by omega)
    exact le_trans hceil hmul

/-- Check that a single `InfLink` maps `(k24, q)` validly into `sp` for `t3 = stepT * q + kT * k24 + remT`. -/
def checkInfLinkMeta (coreTree : BTree BandSpec) (c r24 : ℕ) (kT stepT remT : ℤ) (lk : InfLink) : Bool :=
  match coreTree.get? lk.coreIdx with
  | none => false
  | some sp =>
    let rA := aAdd sp.p1Aff sp.p2Aff
    let t3A := aAdd (aSc 3 sp.aAff) sp.hAff
    let c4 : ℤ := if c == 1 then 0 else 4
    let hA := sp.hAff
    -- Check `k = ck1*k24 + ck0 >= sp.kmin` at `k24 >= 39`!
    let kOk := decide (0 ≤ lk.ck1) && decide (sp.kmin ≤ lk.ck1 * 39 + lk.ck0) && decide (0 < lk.cm1)
    -- Check `rA.eval (ck1*k24 + ck0) (cm1*q + cm0) = 24*k24 + r24` as polynomials in `(k24, q)`!
    let rOk := decide (rA.c2 = 0) && decide (rA.c1 * lk.ck1 = 24) && decide (rA.c0 + rA.c1 * lk.ck0 = (r24 : ℤ))
    -- Check `t3A.eval (ck1*k24 + ck0) (cm1*q + cm0) = 3*(kT*k24 + stepT*q + remT) + c4` as polynomials!
    let t3Ok :=
      decide (t3A.c1 * lk.ck1 = 3 * kT) &&
      decide (t3A.c2 * lk.cm1 = 3 * stepT) &&
      decide (t3A.c0 + t3A.c1 * lk.ck0 + t3A.c2 * lk.cm0 = 3 * remT + c4)
    -- Check `validH c (hA.eval k m)` holds for ALL `k24 >= 39, q >= q_min`!
    -- Since `hA.c2` is 0 or 2:
    --   - if `hA.c2 = 0`: `h = (hA.c0 + hA.c1 * ck0) + (hA.c1 * ck1) * k24`, check `c1*ck1 >= 0`, `% 3 = 0`, and at `k24 = 39`!
    --   - if `hA.c2 = 2`: `h = h0 + 2 * cm1 * q`, with `cm1 % 3 = 0` so `h % 3` is constant, and `h >= 6` (c=1) or `4` (c=2) at `k24=39, q=q_start`!
    let hc0 := hA.c0 + hA.c1 * lk.ck0 + hA.c2 * lk.cm0
    let hc1 := hA.c1 * lk.ck1
    let hc2 := hA.c2 * lk.cm1
    let qMin : ℤ := if c == 1 && decide (kT = 0) && decide (remT < 2) then 1 else 0
    let hMin := hc0 + hc1 * 39 + hc2 * qMin
    let hOk :=
      decide (0 ≤ hc1) && decide (0 ≤ hc2) &&
      decide (hc1 % 3 = 0) && decide (hc2 % 3 = 0) &&
      (if c == 1 then
        (decide (hc0 = 0) && decide (hc1 = 0) && decide (hc2 = 0)) ||
        (decide (6 ≤ hMin) && decide (hc0 % 3 = 0))
       else
        decide (4 ≤ hMin) && decide ((hc0 - 4) % 3 = 0))
    kOk && rOk && t3Ok && hOk

private lemma checkInfLinkMeta_sound
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {coreTree : BTree BandSpec} (hTree : coreTree.all checkBandSpecFull = true)
    {c r24 : ℕ} (hc : c = 1 ∨ c = 2) {kT stepT remT : ℤ} {lk : InfLink}
    (hmeta : checkInfLinkMeta coreTree c r24 kT stepT remT lk = true)
    {k24 q : ℕ} (hk39 : 39 ≤ k24)
    (hq_min : (if c = 1 ∧ kT = 0 ∧ remT < 2 then 1 else 0) ≤ (q : ℤ))
    {t3 : ℕ} (ht3 : (t3 : ℤ) = kT * (k24 : ℤ) + stepT * (q : ℤ) + remT)
    {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hr : odd5.length = 24 * k24 + r24) :
    ∀ sp, coreTree.get? lk.coreIdx = some sp →
      let bnd := linkQBounds sp lk
      bnd.1.1 * (k24 : ℤ) + bnd.1.2.1 ≤ bnd.1.2.2 * (q : ℤ) →
      bnd.2.2.2 * (q : ℤ) ≤ bnd.2.1 * (k24 : ℤ) + bnd.2.2.1 →
      CoreGoal c t3 odd5 := by
  intro sp hget bnd hL hU
  have hchk := BTree.all_get? hTree hget
  simp only [checkInfLinkMeta, hget, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨hk1_nn, hkmin⟩, hcm1_pos⟩, ⟨⟨hr_c2, hr_c1⟩, hr_c0⟩⟩, ⟨⟨ht_c1, ht_c2⟩, ht_c0⟩⟩, ⟨⟨⟨⟨hhc1_nn, hhc2_nn⟩, hhc1_m3⟩, hhc2_m3⟩, hh_base⟩⟩
  let k : ℤ := lk.ck1 * (k24 : ℤ) + lk.ck0
  let m : ℤ := lk.cm1 * (q : ℤ) + lk.cm0
  have hk_ge : sp.kmin ≤ k := by dsimp only [k]; nlinarith
  have hlo : sp.plo * k + sp.dlo ≤ sp.qlo * m := by
    dsimp only [bnd, linkQBounds] at hL; dsimp only [k, m]; linarith
  have hhi : sp.qhi * m ≤ sp.phi * k + sp.dhi := by
    dsimp only [bnd, linkQBounds] at hU; dsimp only [k, m]; linarith
  have hr_eq : sp.p1Aff.eval k m + sp.p2Aff.eval k m = (odd5.length : ℤ) := by
    have h1 : (aAdd sp.p1Aff sp.p2Aff).eval k m = sp.p1Aff.eval k m + sp.p2Aff.eval k m := Aff3.eval_aAdd _ _ k m
    rw [← h1]; simp only [Aff3.eval, hr_c2, zero_mul, add_zero]
    have : (aAdd sp.p1Aff sp.p2Aff).c0 + (aAdd sp.p1Aff sp.p2Aff).c1 * (lk.ck1 * (k24 : ℤ) + lk.ck0) =
           ((aAdd sp.p1Aff sp.p2Aff).c0 + (aAdd sp.p1Aff sp.p2Aff).c1 * lk.ck0) + ((aAdd sp.p1Aff sp.p2Aff).c1 * lk.ck1) * (k24 : ℤ) := by ring
    dsimp only [k]; rw [this, hr_c0, hr_c1, hr]; push_cast; ring
  have ht3_eq : 3 * sp.aAff.eval k m + sp.hAff.eval k m = 3 * (t3 : ℤ) + (if c = 1 then 0 else 4) := by
    have h1 : (aAdd (aSc 3 sp.aAff) sp.hAff).eval k m = 3 * sp.aAff.eval k m + sp.hAff.eval k m := by
      rw [Aff3.eval_aAdd, Aff3.eval_aSc]
    rw [← h1]
    have h2 : (aAdd (aSc 3 sp.aAff) sp.hAff).eval k m =
        ((aAdd (aSc 3 sp.aAff) sp.hAff).c0 + (aAdd (aSc 3 sp.aAff) sp.hAff).c1 * lk.ck0 + (aAdd (aSc 3 sp.aAff) sp.hAff).c2 * lk.cm0) +
        ((aAdd (aSc 3 sp.aAff) sp.hAff).c1 * lk.ck1) * (k24 : ℤ) +
        ((aAdd (aSc 3 sp.aAff) sp.hAff).c2 * lk.cm1) * (q : ℤ) := by
      simp only [Aff3.eval, k, m]; ring
    rw [h2, ht_c0, ht_c1, ht_c2, ht3]
    rcases hc with rfl | rfl <;> simp <;> ring
  have hH_ok : validH c (sp.hAff.eval k m) = true := by
    have hev : sp.hAff.eval k m = (sp.hAff.c0 + sp.hAff.c1 * lk.ck0 + sp.hAff.c2 * lk.cm0) +
        (sp.hAff.c1 * lk.ck1) * (k24 : ℤ) + (sp.hAff.c2 * lk.cm1) * (q : ℤ) := by
      simp only [Aff3.eval, k, m]; ring
    rw [hev]
    rcases Int.dvd_of_emod_eq_zero hhc1_m3 with ⟨q1, hq1⟩
    rcases Int.dvd_of_emod_eq_zero hhc2_m3 with ⟨q2, hq2⟩
    rcases hc with rfl | rfl
    · simp only [validH, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh_base ⊢
      rcases hh_base with ⟨⟨hz0, hz1⟩, hz2⟩ | ⟨hge6, hm0⟩
      · left; rw [hz0, hz1, hz2]; ring
      · right; refine ⟨?_, ?_⟩
        · have hqm : (if (True ∧ kT = 0) ∧ remT < 2 then (1 : ℤ) else 0) ≤ (q : ℤ) := by
            by_cases h1 : kT = 0 <;> by_cases h2 : remT < 2
            · simp only [h1, h2, and_self, ↓reduceIte]; simpa [h1, h2] using hq_min
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          have h1m := Int.mul_le_mul_of_nonneg_left (show (39 : ℤ) ≤ (k24 : ℤ) by omega) hhc1_nn
          have h2m := Int.mul_le_mul_of_nonneg_left hqm hhc2_nn
          linarith
        · have : sp.hAff.c0 + sp.hAff.c1 * lk.ck0 + sp.hAff.c2 * lk.cm0 +
              sp.hAff.c1 * lk.ck1 * (k24 : ℤ) + sp.hAff.c2 * lk.cm1 * (q : ℤ) =
              (sp.hAff.c0 + sp.hAff.c1 * lk.ck0 + sp.hAff.c2 * lk.cm0) + 3 * (q1 * (k24 : ℤ) + q2 * (q : ℤ)) := by
            rw [hq1, hq2]; ring
          rw [this, Int.add_mul_emod_self_left, hm0]
    · simp only [validH, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hh_base ⊢
      rcases hh_base with ⟨hge4, hm0⟩
      simp only [false_and, ↓reduceIte] at hge4
      refine ⟨?_, ?_⟩
      · have h1m := Int.mul_le_mul_of_nonneg_left (show (39 : ℤ) ≤ (k24 : ℤ) by omega) hhc1_nn
        have h2m := Int.mul_le_mul_of_nonneg_left (show (0 : ℤ) ≤ (q : ℤ) by omega) hhc2_nn
        linarith
      · have : sp.hAff.c0 + sp.hAff.c1 * lk.ck0 + sp.hAff.c2 * lk.cm0 +
            sp.hAff.c1 * lk.ck1 * (k24 : ℤ) + sp.hAff.c2 * lk.cm1 * (q : ℤ) - 4 =
            (sp.hAff.c0 + sp.hAff.c1 * lk.ck0 + sp.hAff.c2 * lk.cm0 - 4) + 3 * (q1 * (k24 : ℤ) + q2 * (q : ℤ)) := by
          rw [hq1, hq2]; ring
        rw [this, Int.add_mul_emod_self_left, hm0]
  exact solve_of_bandSpec h4 hC1 hC2 sp hchk hc hodd k m hk_ge hlo hhi hr_eq ht3_eq hH_ok

/-- Check consecutive overlap along a chain `lks` of `InfLink`s from `(aU_prev, bU_prev, dU_prev)` up to end predicate. -/
def checkChainLinks (coreTree : BTree BandSpec) (c r24 : ℕ) (kT stepT remT : ℤ)
    (endOk : ℤ → ℤ → ℤ → Bool) (aU0 bU0 dU0 : ℤ) : List InfLink → Bool
  | [] => endOk aU0 bU0 dU0
  | lk :: rest =>
    checkInfLinkMeta coreTree c r24 kT stepT remT lk &&
    match coreTree.get? lk.coreIdx with
    | none => false
    | some sp =>
      let ((aL, bL, dL), (aU, bU, dU)) := linkQBounds sp lk
      (noGapInf aU0 bU0 dU0 aL bL dL 39 ||
       (noGapInf aU0 bU0 dU0 aL bL dL 80 && noGapRange aU0 bU0 dU0 aL bL dL 39 41)) &&
      checkChainLinks coreTree c r24 kT stepT remT endOk aU bU dU rest

private lemma checkChainLinks_sound
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {coreTree : BTree BandSpec} (hTree : coreTree.all checkBandSpecFull = true)
    {c r24 : ℕ} (hc : c = 1 ∨ c = 2) {kT stepT remT : ℤ}
    {endOk : ℤ → ℤ → ℤ → Bool}
    {k24 q : ℕ} (hk39 : 39 ≤ k24)
    (hq_min : (if c = 1 ∧ kT = 0 ∧ remT < 2 then 1 else 0) ≤ (q : ℤ))
    {t3 : ℕ} (ht3 : (t3 : ℤ) = kT * (k24 : ℤ) + stepT * (q : ℤ) + remT)
    {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hr : odd5.length = 24 * k24 + r24)
    (hend : ∀ aU bU dU, endOk aU bU dU = true → dU * (q : ℤ) ≤ aU * (k24 : ℤ) + bU) :
    ∀ (lks : List InfLink) (aU0 bU0 dU0 : ℤ),
      checkChainLinks coreTree c r24 kT stepT remT endOk aU0 bU0 dU0 lks = true →
      aU0 * (k24 : ℤ) + bU0 < dU0 * (q : ℤ) →
      CoreGoal c t3 odd5 := by
  intro lks
  induction lks with
  | nil =>
    intro aU0 bU0 dU0 hchk hgt
    exact absurd (hend aU0 bU0 dU0 hchk) (by omega)
  | cons lk rest ih =>
    intro aU0 bU0 dU0 hchk hgt
    simp only [checkChainLinks, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hmeta, hrest⟩
    cases hget : coreTree.get? lk.coreIdx with
    | none => rw [hget] at hrest; cases hrest
    | some sp =>
      rw [hget] at hrest
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hrest
      rcases hrest with ⟨hgap, htail⟩
      have hL : (linkQBounds sp lk).1.1 * (k24 : ℤ) + (linkQBounds sp lk).1.2.1 ≤ (linkQBounds sp lk).1.2.2 * (q : ℤ) := by
        rcases hgap with h39 | ⟨hinf, hrng⟩
        · exact noGapInf_sound (k0 := 39) (by omega) h39 hgt
        · exact noGap_sound (k0 := 39) (cnt := 41) (by omega) hinf hrng hgt
      by_cases hU : (linkQBounds sp lk).2.2.2 * (q : ℤ) ≤ (linkQBounds sp lk).2.1 * (k24 : ℤ) + (linkQBounds sp lk).2.2.1
      · exact checkInfLinkMeta_sound h4 hC1 hC2 hTree hc hmeta hk39 hq_min ht3 hodd hr sp hget hL hU
      · exact ih _ _ _ htail (by dsimp only [linkQBounds] at hU ⊢; omega)

/-- Lower infinite chain checker for `(c, r24, t3m6)` covering `q_start ≤ q` up to `6*q + t3m6 ≤ 15*k24`. -/
def checkLowChain (coreTree : BTree BandSpec) (c r24 t3m6 : ℕ) (lks : List InfLink) : Bool :=
  match lks with
  | [] => false
  | lk0 :: rest =>
    checkInfLinkMeta coreTree c r24 0 6 (t3m6 : ℤ) lk0 &&
    match coreTree.get? lk0.coreIdx with
    | none => false
    | some sp0 =>
      let ((aL, bL, dL), (aU, bU, dU)) := linkQBounds sp0 lk0
      let qStart : ℤ := if c == 1 && decide (t3m6 < 2) then 1 else 0
      let startOk := decide (0 < dL) && decide (aL ≤ 0) && decide (aL * 39 + bL ≤ dL * qStart)
      let endFn := fun aUe bUe dUe =>
        decide (0 < dUe) &&
        decide (15 * dUe ≤ 6 * aUe) &&
        decide (0 ≤ (6 * aUe - 15 * dUe) * 39 + 6 * bUe + (t3m6 : ℤ) * dUe)
      startOk && checkChainLinks coreTree c r24 0 6 (t3m6 : ℤ) endFn aU bU dU rest

lemma checkLowChain_sound
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {coreTree : BTree BandSpec} (hTree : coreTree.all checkBandSpecFull = true)
    {c r24 t3m6 : ℕ} (hc : c = 1 ∨ c = 2) {lks : List InfLink}
    (hchk : checkLowChain coreTree c r24 t3m6 lks = true)
    {k24 t3 : ℕ} (hk39 : 39 ≤ k24) (ht3_m6 : t3 % 6 = t3m6)
    (ht3_lo : c = 1 → 2 ≤ t3) (ht3_hi : t3 ≤ 15 * k24)
    {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hr : odd5.length = 24 * k24 + r24) :
    CoreGoal c t3 odd5 := by
  cases lks with
  | nil => simp [checkLowChain] at hchk
  | cons lk0 rest =>
    simp only [checkLowChain, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hmeta0, hrest⟩
    cases hget0 : coreTree.get? lk0.coreIdx with
    | none => rw [hget0] at hrest; cases hrest
    | some sp0 =>
      rw [hget0] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      rcases hrest with ⟨⟨⟨hdL, haL⟩, hst⟩, hchain⟩
      let q := t3 / 6
      have ht3_eq : (t3 : ℤ) = 0 * (k24 : ℤ) + 6 * (q : ℤ) + (t3m6 : ℤ) := by omega
      have hq_min : (if c = 1 ∧ (0 : ℤ) = 0 ∧ (t3m6 : ℤ) < 2 then (1 : ℤ) else 0) ≤ (q : ℤ) := by
        split_ifs with hcond
        · have := ht3_lo hcond.1; omega
        · omega
      have hL0 : (linkQBounds sp0 lk0).1.1 * (k24 : ℤ) + (linkQBounds sp0 lk0).1.2.1 ≤
          (linkQBounds sp0 lk0).1.2.2 * (q : ℤ) := by
        have hqst : (if c = 1 ∧ t3m6 < 2 then (1 : ℤ) else 0) ≤ (q : ℤ) := by
          by_cases hc1 : c = 1 <;> by_cases ht : t3m6 < 2
          · simp only [hc1, ht, and_self, ↓reduceIte]; have := ht3_lo hc1; omega
          · simp [hc1, ht]
          · simp [hc1]
          · simp [hc1]
        have hqeq : (if (c == 1) = true ∧ t3m6 < 2 then (1 : ℤ) else 0) =
            (if c = 1 ∧ t3m6 < 2 then (1 : ℤ) else 0) := by
          by_cases hc1 : c = 1 <;> by_cases ht : t3m6 < 2 <;> simp [hc1, ht]
        dsimp only [linkQBounds] at hdL haL hst ⊢
        rw [hqeq] at hst
        have h1m := Int.mul_le_mul_of_nonneg_right (show (39 : ℤ) ≤ (k24 : ℤ) by omega) (show 0 ≤ -(sp0.plo * lk0.ck1) by omega)
        have h2m := Int.mul_le_mul_of_nonneg_left hqst (by omega : 0 ≤ sp0.qlo * lk0.cm1)
        linarith
      by_cases hU0 : (linkQBounds sp0 lk0).2.2.2 * (q : ℤ) ≤
          (linkQBounds sp0 lk0).2.1 * (k24 : ℤ) + (linkQBounds sp0 lk0).2.2.1
      · exact checkInfLinkMeta_sound h4 hC1 hC2 hTree hc hmeta0 hk39 hq_min ht3_eq hodd hr sp0 hget0 hL0 hU0
      · refine checkChainLinks_sound h4 hC1 hC2 hTree hc hk39 hq_min ht3_eq hodd hr ?_ rest _ _ _ hchain (by dsimp only [linkQBounds] at hU0 ⊢; omega)
        intro aUe bUe dUe he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        rcases he with ⟨⟨hdUe, hsl⟩, h39⟩
        have : 6 * (q : ℤ) + (t3m6 : ℤ) ≤ 15 * (k24 : ℤ) := by omega
        nlinarith

/-- Upper infinite chain checker for `(c, r24, um24)` covering `u = t3 - 2*k24 = 24*q + um24`
    from `13*k24 ≤ u` up to `u < 22*k24 + r24 + 36` (where RegC takes over!). -/
def checkUpChain (coreTree : BTree BandSpec) (c r24 um24 : ℕ) (lks : List InfLink) : Bool :=
  match lks with
  | [] => false
  | lk0 :: rest =>
    checkInfLinkMeta coreTree c r24 2 24 (um24 : ℤ) lk0 &&
    match coreTree.get? lk0.coreIdx with
    | none => false
    | some sp0 =>
      let ((aL, bL, dL), (aU, bU, dU)) := linkQBounds sp0 lk0
      let startOk :=
        decide (0 < dL) &&
        decide (0 ≤ 13 * dL - 24 * aL) &&
        decide (0 ≤ (13 * dL - 24 * aL) * 39 - (um24 : ℤ) * dL - 24 * bL)
      let endFn := fun aUe bUe dUe =>
        decide (0 < dUe) &&
        decide (0 ≤ 24 * aUe - 22 * dUe) &&
        (decide (0 ≤ (24 * aUe - 22 * dUe) * 39 + 24 * bUe - ((r24 : ℤ) + 36 - (um24 : ℤ)) * dUe) ||
         (decide (0 ≤ (24 * aUe - 22 * dUe) * 80 + 24 * bUe - ((r24 : ℤ) + 36 - (um24 : ℤ)) * dUe) &&
          (List.range 41).all (fun dk =>
            let k : ℤ := (39 + dk : ℕ)
            decide ((22 * k + (r24 : ℤ) + 35 - (um24 : ℤ)) / 24 ≤ (aUe * k + bUe) / dUe))))
      startOk && checkChainLinks coreTree c r24 2 24 (um24 : ℤ) endFn aU bU dU rest

lemma checkUpChain_sound
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {coreTree : BTree BandSpec} (hTree : coreTree.all checkBandSpecFull = true)
    {c r24 um24 : ℕ} (hc : c = 1 ∨ c = 2) {lks : List InfLink}
    (hchk : checkUpChain coreTree c r24 um24 lks = true)
    {k24 t3 : ℕ} (hk39 : 39 ≤ k24)
    (ht3_lo : 15 * k24 ≤ t3) (ht3_hi : t3 < 24 * k24 + r24 + 36)
    (hu_m24 : (t3 - 2 * k24) % 24 = um24)
    {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hr : odd5.length = 24 * k24 + r24) :
    CoreGoal c t3 odd5 := by
  cases lks with
  | nil => simp [checkUpChain] at hchk
  | cons lk0 rest =>
    simp only [checkUpChain, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hmeta0, hrest⟩
    cases hget0 : coreTree.get? lk0.coreIdx with
    | none => rw [hget0] at hrest; cases hrest
    | some sp0 =>
      rw [hget0] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      rcases hrest with ⟨⟨⟨hdL, hsl0⟩, h39s⟩, hchain⟩
      let u := t3 - 2 * k24
      let q := u / 24
      have ht3_eq : (t3 : ℤ) = 2 * (k24 : ℤ) + 24 * (q : ℤ) + (um24 : ℤ) := by omega
      have hq_min : (if c = 1 ∧ (2 : ℤ) = 0 ∧ (um24 : ℤ) < 2 then (1 : ℤ) else 0) ≤ (q : ℤ) := by simp
      have hL0 : (linkQBounds sp0 lk0).1.1 * (k24 : ℤ) + (linkQBounds sp0 lk0).1.2.1 ≤
          (linkQBounds sp0 lk0).1.2.2 * (q : ℤ) := by
        have hq_ge : 13 * (k24 : ℤ) - (um24 : ℤ) ≤ 24 * (q : ℤ) := by omega
        dsimp only [linkQBounds] at hdL hsl0 h39s ⊢; nlinarith
      by_cases hU0 : (linkQBounds sp0 lk0).2.2.2 * (q : ℤ) ≤
          (linkQBounds sp0 lk0).2.1 * (k24 : ℤ) + (linkQBounds sp0 lk0).2.2.1
      · exact checkInfLinkMeta_sound h4 hC1 hC2 hTree hc hmeta0 hk39 hq_min ht3_eq hodd hr sp0 hget0 hL0 hU0
      · refine checkChainLinks_sound h4 hC1 hC2 hTree hc hk39 hq_min ht3_eq hodd hr ?_ rest _ _ _ hchain (by dsimp only [linkQBounds] at hU0 ⊢; omega)
        intro aUe bUe dUe he
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at he
        rcases he with ⟨⟨hdUe, hsl⟩, h39 | ⟨h80, hrng⟩⟩
        · have hq_hi : 24 * (q : ℤ) ≤ 22 * (k24 : ℤ) + (r24 : ℤ) + 35 - (um24 : ℤ) := by omega
          nlinarith
        · have hq_hi : 24 * (q : ℤ) ≤ 22 * (k24 : ℤ) + (r24 : ℤ) + 35 - (um24 : ℤ) := by omega
          by_cases hbig : 80 ≤ k24
          · nlinarith
          · have hr1 := hrng (k24 - 39) (List.mem_range.mpr (by omega))
            have hk_eq : ((39 + (k24 - 39) : ℕ) : ℤ) = (k24 : ℤ) := by omega
            rw [hk_eq] at hr1
            have hq_le_f : (q : ℤ) ≤ (22 * (k24 : ℤ) + (r24 : ℤ) + 35 - (um24 : ℤ)) / 24 := by omega
            have hq_le : (q : ℤ) ≤ (aUe * (k24 : ℤ) + bUe) / dUe := le_trans hq_le_f hr1
            have hdiv := Int.mul_ediv_add_emod (aUe * (k24 : ℤ) + bUe) dUe
            have hmod := Int.emod_nonneg (aUe * (k24 : ℤ) + bUe) (b := dUe) (by omega)
            have hmul := Int.mul_le_mul_of_nonneg_left hq_le (by omega : 0 ≤ dUe)
            linarith

structure FinTableU where
  c : ℕ
  t3 : ℕ
  r : ℕ
  cs : List (List ℕ)

def checkFinTableU (ft : FinTableU) : Bool :=
  let ksFree := if ft.c == 1 then List.replicate ft.t3 3 else 4 :: List.replicate ft.t3 3
  let ks := ksFree ++ List.replicate ft.r 5
  (ft.cs.map List.length == ks) && verifyTableUBool ks.sum ft.r ft.cs

/-- Check that `REG_A_H0` (indices `0..17` in `allBSTree`) covers ALL `r ≥ 936` at `c = 1, t3 = 0`! -/
def checkRegAH0Inf (bsTree : BTree BandSpec) : Bool :=
  (List.range 36).all fun r36 =>
    (List.range 18).any fun idx =>
      match bsTree.get? idx with
      | none => false
      | some sp =>
        let r0 := sp.p1Aff.c0 + sp.p2Aff.c0
        let r1 := sp.p1Aff.c1 + sp.p2Aff.c1
        decide (0 < r1) && decide ((36 : ℤ) % r1 = 0) &&
        decide (((r36 : ℤ) - r0) % r1 = 0) &&
        decide (sp.kmin * r1 ≤ 936 + (r36 : ℤ) - r0) &&
        decide (sp.aAff = aC 0) && decide (sp.hAff = aC 0) &&
        decide (sp.plo = 0) && decide (sp.dlo = 0) && decide (sp.phi = 0) && decide (sp.dhi = 0)

lemma solve_c1_t3_0_large
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {bsTree : BTree BandSpec} (hTree : bsTree.all checkBandSpecFull = true)
    (hInf : checkRegAH0Inf bsTree = true)
    {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) (hr : 936 ≤ odd5.length) :
    CoreGoal 1 0 odd5 := by
  simp only [checkRegAH0Inf, List.all_eq_true, List.any_eq_true] at hInf
  rcases hInf (odd5.length % 36) (List.mem_range.mpr (Nat.mod_lt _ (by omega))) with ⟨idx, _, hok⟩
  cases hget : bsTree.get? idx with
  | none => rw [hget] at hok; cases hok
  | some sp =>
    rw [hget] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1_pos, h36_div⟩, hr36_div⟩, hkmin⟩, ha0⟩, hh0⟩, hplo⟩, hdlo⟩, hphi⟩, hdhi⟩
    have hchk := BTree.all_get? hTree hget
    have hres : sp.resOk = true := (Bool.and_eq_true _ _).mp hchk |>.2
    have hp1c2 : sp.p1Aff.c2 = 0 := by simp only [BandSpec.resOk, Bool.and_eq_true, decide_eq_true_eq] at hres; exact hres.1.1.1.1
    have hp2c2 : sp.p2Aff.c2 = 0 := by simp only [BandSpec.resOk, Bool.and_eq_true, decide_eq_true_eq] at hres; exact hres.1.1.1.2
    let r0 := sp.p1Aff.c0 + sp.p2Aff.c0
    let r1 := sp.p1Aff.c1 + sp.p2Aff.c1
    have hdiv_r : r1 ∣ ((odd5.length : ℤ) - r0) := by
      have h1 : (odd5.length : ℤ) - r0 = 36 * ((odd5.length / 36 : ℕ) : ℤ) + ((odd5.length % 36 : ℕ) : ℤ) - r0 := by omega
      rw [h1]
      rcases Int.dvd_of_emod_eq_zero h36_div with ⟨q1, hq1⟩
      rcases Int.dvd_of_emod_eq_zero hr36_div with ⟨q2, hq2⟩
      refine ⟨q1 * ((odd5.length / 36 : ℕ) : ℤ) + q2, ?_⟩
      have : 36 * ((odd5.length / 36 : ℕ) : ℤ) + ((odd5.length % 36 : ℕ) : ℤ) - r0 =
          36 * ((odd5.length / 36 : ℕ) : ℤ) + (((odd5.length % 36 : ℕ) : ℤ) - r0) := by ring
      rw [this, hq1, hq2]; ring
    let k : ℤ := ((odd5.length : ℤ) - r0) / r1
    have hmul : r1 * k = (odd5.length : ℤ) - r0 := Int.mul_ediv_cancel' hdiv_r
    have hk_ge : sp.kmin ≤ k := by
      have : (936 : ℤ) + ((odd5.length % 36 : ℕ) : ℤ) ≤ (odd5.length : ℤ) := by omega
      nlinarith
    refine solve_of_bandSpec h4 hC1 hC2 sp hchk (Or.inl rfl) hodd k 0 hk_ge
      (by rw [hplo, hdlo]; simp) (by rw [hphi, hdhi]; simp) ?_ ?_ ?_
    · simp only [Aff3.eval, hp1c2, hp2c2, mul_zero, add_zero]
      have : sp.p1Aff.c0 + sp.p1Aff.c1 * k + (sp.p2Aff.c0 + sp.p2Aff.c1 * k) = r0 + r1 * k := by dsimp only [r0, r1]; ring
      rw [this, hmul]; omega
    · rw [ha0, hh0, Aff3.eval_aC]; simp
    · rw [hh0, Aff3.eval_aC]; decide
-- ============================================================================
-- STAGE 4.4 FAST: Pre-Indexed Pure-Nat + Closed-Form Geometric GMP Bitmask
--                 Finite-Box Row Verifier (`checkRemRowsFast`)
-- ============================================================================

private abbrev nA := Nat.add
private abbrev nS := Nat.sub
private abbrev nM := Nat.mul
private abbrev nD := Nat.div
private abbrev nR := Nat.mod
private abbrev nL := Nat.ble
private abbrev nE := Nat.beq
private abbrev nH := Nat.shiftLeft

def pow2m1 (s : ℕ) : ℕ := match s with | 0 => 1 | _ => nS (Nat.pow 2 s) 1

def maskShift (a2 a2div cnt t0 : ℕ) : ℕ :=
  match a2 with
  | 0 => nH 1 t0
  | _ => nH (nD (nS (Nat.pow 2 (nM a2 cnt)) 1) a2div) t0

def nMax (a b : ℕ) : ℕ := match nL a b with | true => b | false => a
def nCdiv (a b d : ℕ) : ℕ := match nL a b with | true => 0 | false => nD (nS (nA a (nS d 1)) b) d
def nXor (a m : ℕ) : ℕ := Nat.xor a (Nat.land a m)
def onNN {α : Type} (z : ℤ) (d : α) (f : ℕ → α) : α := match z with | Int.ofNat n => f n | Int.negSucc _ => d
def onPos {α : Type} (z : ℤ) (d : α) (f : ℕ → α) : α := match z with | Int.ofNat (n + 1) => f (n + 1) | _ => d
def gd {α : Type} (b : Bool) (d x : α) : α := match b with | true => x | false => d
def bIf {α : Type} (b : Bool) (x y : α) : α := match b with | true => x | false => y

private abbrev bE := @Nat.eq_of_beq_eq_true
private abbrev bL := @Nat.le_of_ble_eq_true
private abbrev t1 := @Nat.testBit_one_eq_true_iff_self_eq_zero
private abbrev tS := @Nat.testBit_shiftLeft
private lemma ble_t {a b : ℕ} (h : a ≤ b) : nL a b = true := Nat.ble_eq_true_of_le h
private lemma ble_f {a b : ℕ} (h : nL a b = false) : b < a := by
  by_contra hle; rw [ble_t (by omega)] at h; cases h
private lemma nMax_eq (a b : ℕ) : nMax a b = max a b := by
  dsimp only [nMax]; cases h : nL a b
  · exact (max_eq_left (Nat.le_of_lt (ble_f h))).symm
  · exact (max_eq_right (bL h)).symm
private lemma max4_le {a b c d : ℕ} :
    let k := nMax (nMax a b) (nMax c d); a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k := by
  dsimp only; rw [nMax_eq, nMax_eq, nMax_eq]; omega
private lemma cdiv_ge {a d : ℕ} (hd : 0 < d) : a ≤ d * ((a + d - 1) / d) := by
  have := Nat.div_add_mod (a + d - 1) d; have := Nat.mod_lt (a + d - 1) hd; omega
private lemma nCdiv_le {a b d k : ℕ} (hd : 0 < d) (hk : nCdiv a b d ≤ k) : a ≤ b + d * k := by
  dsimp only [nCdiv] at hk; cases h : nL a b <;> rw [h] at hk
  · have := ble_f h; have := @cdiv_ge (a - b) d hd; change (a + (d - 1) - b) / d ≤ k at hk
    rw [show a - b + d - 1 = a + (d - 1) - b by omega] at this
    have := Nat.mul_le_mul_left d hk; omega
  · have := bL h; omega
private lemma bit_ch {a b c t : ℕ} {P : Prop} (ha : a.testBit t = true) (hc : c.testBit t = false)
    (h1 : a.testBit t = true → b.testBit t = false → P)
    (h2 : b.testBit t = true → c.testBit t = false → P) : P :=
  match hb : b.testBit t with | true => h2 hb hc | false => h1 ha hb
private lemma mbT {a b x t : ℕ} (h : (match nL a b with | false => 0 | true => x).testBit t = true) :
    a ≤ b ∧ x.testBit t = true := by
  cases hb : nL a b <;> rw [hb] at h
  · simp at h
  · exact ⟨bL hb, h⟩
private lemma mbF {a b x t : ℕ} (h : (match nL a b with | true => 0 | false => x).testBit t = true) :
    b < a ∧ x.testBit t = true := by
  cases hb : nL a b <;> rw [hb] at h
  · exact ⟨ble_f hb, h⟩
  · simp at h
private lemma sh1_tb {sh t : ℕ} (h : (nH 1 sh).testBit t = true) : t = sh := by
  change (1 <<< sh).testBit t = true at h; rw [tS, Bool.and_eq_true, decide_eq_true_eq] at h
  have := t1.mp h.2; omega
private lemma xor_tb {rem m t : ℕ} (hr : rem.testBit t = true) (hs : (nXor rem m).testBit t = false) :
    m.testBit t = true := by
  change (rem ^^^ (rem &&& m)).testBit t = false at hs
  rw [Nat.testBit_xor, Nat.testBit_land, hr] at hs; cases hm : m.testBit t <;> simp [hm] at hs; rfl
private lemma xor_b1 {rem sh t : ℕ} (h1 : rem.testBit t = true) (h2 : (nXor rem (nH 1 sh)).testBit t = false) :
    t = sh := sh1_tb (xor_tb h1 h2)
private lemma scan1 {rem m t : ℕ} {f : ℕ → ℕ} {P : Prop} (hr : rem.testBit t = true)
    (hs : (match nE rem 0 with | true => 0 | false => match nE m 0 with | true => f rem | false => f (nXor rem m)).testBit t = false)
    (h1 : m.testBit t = true → P) (h2 : ∀ r', r'.testBit t = true → (f r').testBit t = false → P) : P := by
  cases hz : nE rem 0 <;> rw [hz] at hs
  · cases hm : nE m 0 <;> rw [hm] at hs
    · exact bit_ch hr hs (fun a b => h1 (xor_tb a b)) (h2 _)
    · exact h2 _ hr hs
  · have := bE hz; subst this; simp at hr

private lemma geo_tb (s : ℕ) (hs : 0 < s) :
    ∀ n, (2 ^ s - 1) ∣ (2 ^ (s * n) - 1) ∧ ∀ y, ((2 ^ (s * n) - 1) / (2 ^ s - 1)).testBit y = true → ∃ j < n, y = s * j
  | 0 => ⟨by simp, fun _ h => by simp at h⟩
  | n + 1 => by
    have h2s : 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) hs
    rcases geo_tb s hs n with ⟨⟨q, hq⟩, ih⟩
    have hst : 2 ^ (s * (n + 1)) - 1 = (2 ^ s - 1) * (2 ^ s * q + 1) := by
      have := @Nat.one_le_two_pow (s * n)
      have h1 : 2 ^ (s * (n + 1)) = 2 ^ s * 2 ^ (s * n) := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      have := Nat.le_mul_of_pos_right (2 ^ s) (by omega : 0 < 2 ^ (s * n))
      have h2 : 2 ^ (s * (n + 1)) - 1 = 2 ^ s * (2 ^ (s * n) - 1) + (2 ^ s - 1) := by
        rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      rw [h2, hq]; ring
    refine ⟨⟨2 ^ s * q + 1, hst⟩, fun y h => ?_⟩
    rw [hst, Nat.mul_div_cancel_left _ (by omega), Nat.testBit_two_pow_mul_add q (by omega : 1 < 2 ^ s)] at h
    split_ifs at h with hlt
    · have := t1.mp h; exact ⟨0, by omega, by omega⟩
    · rw [← Nat.mul_div_cancel_left q (by omega : 0 < 2 ^ s - 1), ← hq] at h
      rcases ih (y - s) h with ⟨j, hj, hyj⟩
      exact ⟨j + 1, by omega, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
private lemma maskShift_tb {s cnt t0 x : ℕ} (hc : 0 < cnt)
    (hb : (maskShift s (pow2m1 s) cnt t0).testBit x = true) :
    ∃ j < cnt, x = t0 + s * j := by
  cases s with
  | zero => exact ⟨0, hc, by have := sh1_tb hb; omega⟩
  | succ s =>
    change (((2 ^ ((s + 1) * cnt) - 1) / (2 ^ (s + 1) - 1)) <<< t0).testBit x = true at hb
    rw [tS, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases (geo_tb (s + 1) (Nat.succ_pos s) cnt).2 (x - t0) hb.2 with ⟨j, hj, hxj⟩; exact ⟨j, hj, by omega⟩
private lemma tgtMask_tb {r t : ℕ} (h1 : 4 ≤ t + r) (h2 : t < max (r + 36) (74 - r)) :
    (nS (nH 1 (max (r + 36) (74 - r))) (nH 1 (4 - r))).testBit t = true := by
  set hi := max (r + 36) (74 - r); set lo := 4 - r
  have hf : nS (nH 1 hi) (nH 1 lo) = (2 ^ (hi - lo) - 1) <<< lo := by
    change 1 <<< hi - 1 <<< lo = _; simp only [Nat.shiftLeft_eq, one_mul]
    rw [show 2 ^ hi = 2 ^ (hi - lo) * 2 ^ lo by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)], Nat.sub_mul, one_mul]
  rw [hf, tS, decide_eq_true (by omega), Bool.true_and, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)

private lemma onNN_ok {P : α → Prop} {z : ℤ} {d : α} {f : ℕ → α} (hd : P d)
    (hf : ∀ n : ℕ, z = (n : ℤ) → P (f n)) : P (onNN z d f) := by
  cases z with | ofNat n => exact hf n rfl | negSucc _ => exact hd
private lemma onPos_ok {P : α → Prop} {z : ℤ} {d : α} {f : ℕ → α} (hd : P d)
    (hf : ∀ n : ℕ, 0 < n → z = (n : ℤ) → P (f n)) : P (onPos z d f) := by
  cases z with
  | ofNat n => cases n with | zero => exact hd | succ m => exact hf (m + 1) (Nat.succ_pos m) rfl
  | negSucc _ => exact hd
private lemma gd_ok {P : α → Prop} {b : Bool} {d x : α} (hd : P d) (hx : b = true → P x) : P (gd b d x) := by
  cases b; exact hd; exact hx rfl
private lemma bIf_ok {P : α → Prop} {b : Bool} {x y : α} (hx : b = true → P x) (hy : b = false → P y) :
    P (bIf b x y) := by
  cases b; exact hy rfl; exact hx rfl

/-! ### Runtime Verifier -/

inductive MiniTail where
  | ap (tC0 tC1 a2 a2div h0P h1 : ℕ)
  | h2 (a1 a0P h0P h1 : ℕ)

inductive MiniBS where
  | mk (r0 r1 rMin plo qlo dloA phi qhi dhiP : ℕ) (tl : MiniTail)

def evalTail (isC1 : Bool) (tLim k mLo mHi : ℕ) : MiniTail → ℕ
  | .ap tC0 tC1 a2 a2div h0P h1 =>
    let hP := nA h0P (nM h1 k)
    match (match isC1 with | true => nL 306 hP || nE hP 300 | false => nL 304 hP) with
    | false => 0
    | true =>
      let t0P := nA (nA tC0 (nM tC1 k)) (nM a2 mLo)
      match nL 7600 t0P with
      | false => 0
      | true =>
        let t0 := nS t0P 7600
        match nL tLim t0 with
        | true => 0 | false => maskShift a2 a2div (nA (nS mHi mLo) 1) t0
  | .h2 a1 a0P h0P h1 =>
    let h0k := nA h0P (nM h1 k)
    let (hReq, cOff) := match isC1 with | true => (906, 0) | false => (904, 4)
    let m1v := nMax mLo (nCdiv hReq h0k 2)
    let h0kc := nS h0k cOff
    let m2v := nA m1v (nR (nA h0kc (nM 2 m1v)) 3)
    match nL m2v mHi with
    | false => 0
    | true =>
      let t0P := nA (nA a0P (nM a1 k)) (nD (nA h0kc (nM 2 m2v)) 3)
      match nL 600 t0P with
      | false => 0
      | true =>
        let t0 := nS t0P 600
        match nL tLim t0 with
        | true => 0 | false => maskShift 2 3 (nA (nD (nS mHi m2v) 3) 1) t0

def evalMini (isC1 : Bool) (r tLim : ℕ) : MiniBS → ℕ
  | .mk r0 r1 rMin plo qlo dloA phi qhi dhiP tl =>
    match nL rMin r with
    | false => 0
    | true =>
      match (match r1 with | 0 => nE r r0 | _ => nE (nR (nS r r0) r1) 0) with
      | false => 0
      | true =>
        let k := match r1 with | 0 => 0 | _ => nD (nS r r0) r1
        let mLo := nD (nA (nM plo k) dloA) qlo
        let mHi := nD (nA (nM phi k) dhiP) qhi
        match nL mLo mHi with
        | false => 0
        | true => evalTail isC1 tLim k mLo mHi tl

def scanMini (isC1 : Bool) (r tLim : ℕ) : List MiniBS → ℕ → ℕ
  | [], rem => rem
  | mb :: tl, rem =>
    match nE rem 0 with
    | true => 0
    | false =>
      let m := evalMini isC1 r tLim mb
      match nE m 0 with
      | true => scanMini isC1 r tLim tl rem
      | false => scanMini isC1 r tLim tl (nXor rem m)

inductive BSIdx where
  | mk (e1 o1 e2 o2 : List MiniBS)

def okM (r1 r0 m24 r12 : ℕ) : Bool :=
  match nE r1 12 with | true => nE (nR r0 12) r12 | false => match nE r1 24 with | true => nE (nR r0 24) m24 | false => true

def pushB (r1 r0 e24 o24 r12 : ℕ) (c1 c2 : Bool) (mb : MiniBS) : BSIdx → BSIdx
  | .mk e1 o1 e2 o2 =>
    let okE := okM r1 r0 e24 r12; let okO := okM r1 r0 o24 r12
    .mk (if c1 && okE then mb :: e1 else e1) (if c1 && okO then mb :: o1 else o1)
        (if c2 && okE then mb :: e2 else e2) (if c2 && okO then mb :: o2 else o2)

def addBS (rLo rHi e24 o24 r12 : ℕ) (sp : BandSpec) (idx : BSIdx) : BSIdx :=
  onNN (sp.p1Aff.c0 + sp.p2Aff.c0) idx fun r0 =>
  onNN (sp.p1Aff.c1 + sp.p2Aff.c1) idx fun r1 =>
  onNN sp.kmin idx fun km =>
  onNN sp.plo idx fun plo =>
  onPos sp.qlo idx fun qlo =>
  onNN (sp.dlo + 300 * sp.qlo) idx fun dloP =>
  onNN sp.phi idx fun phi =>
  onPos sp.qhi idx fun qhi =>
  onNN (sp.dhi + 300 * sp.qhi) idx fun dhiP =>
  onNN sp.aAff.c1 idx fun a1 =>
  onNN sp.aAff.c2 idx fun a2 =>
  onNN (sp.hAff.c0 + 300) idx fun h0P =>
  onNN sp.hAff.c1 idx fun h1 =>
  let rMin := nA r0 (nM r1 km)
  gd (nL rMin rHi && (match r1 with | 0 => nE km 0 && nL rLo r0 && nL r0 rHi | _ => true)) idx (
    let dloA := nS (nA dloP qlo) 1
    bIf (sp.hAff.c2 == 0)
      (onNN (sp.aAff.c0 + 7500 - 300 * sp.aAff.c2) idx fun a0P =>
       gd (nE (nR h1 3) 0) idx (
         let a2div := pow2m1 a2
         bIf (nE (nR h0P 3) 0)
           (pushB r1 r0 e24 o24 r12 true false
             (.mk r0 r1 rMin plo qlo dloA phi qhi dhiP (.ap (nA (nD h0P 3) a0P) (nA (nD h1 3) a1) a2 a2div h0P h1)) idx)
           (gd (nE (nR h0P 3) 1 && nL 4 h0P) idx
             (pushB r1 r0 e24 o24 r12 false true
               (.mk r0 r1 rMin plo qlo dloA phi qhi dhiP (.ap (nA (nD (nS h0P 4) 3) a0P) (nA (nD h1 3) a1) a2 a2div h0P h1)) idx))))
      (gd (sp.hAff.c2 == 2 && nE a2 0 && nL 4 h0P) idx
        (onNN (sp.aAff.c0 + 300) idx fun a0P =>
          pushB r1 r0 e24 o24 r12 true true (.mk r0 r1 rMin plo qlo dloA phi qhi dhiP (.h2 a1 a0P h0P h1)) idx)))

def buildBSGo (rLo rHi e24 o24 r12 : ℕ) : List BandSpec → BSIdx
  | [] => .mk [] [] [] []
  | sp :: tl => addBS rLo rHi e24 o24 r12 sp (buildBSGo rLo rHi e24 o24 r12 tl)

def subRow0D (r : ℕ) : List BandSpec0D → ℕ → ℕ → ℕ × ℕ × List BandSpec0D
  | [], r1, r2 => (r1, r2, [])
  | sp :: tl, r1, r2 =>
    let sr := nA sp.p1 sp.p2
    match nL r sr with
    | false => subRow0D r tl r1 r2
    | true => match nE sr r with
      | false => (r1, r2, sp :: tl)
      | true =>
        if validH 1 (sp.h : ℤ) then subRow0D r tl (nXor r1 (nH 1 (nA sp.a (nD sp.h 3)))) r2
        else if validH 2 (sp.h : ℤ) then subRow0D r tl r1 (nXor r2 (nH 1 (nA sp.a (nD (nS sp.h 4) 3))))
        else subRow0D r tl r1 r2

def subTU (c r : ℕ) : List FinTableU → ℕ → ℕ
  | [], rem => rem
  | ft :: tl, rem =>
    if ft.r == r && ft.c == c then subTU c r tl (nXor rem (nH 1 ft.t3))
    else subTU c r tl rem


def rc24PairTbl (isC1 : Bool) : List (ℕ × ℕ) :=
  if isC1 then [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)] else [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]

def InRC24 (isC1 : Bool) (t3 r : ℕ) : Prop :=
  let p := (rc24PairTbl isC1).getD ((t3 + r) % 12) (74, 36)
  p.1 ≤ t3 + r ∧ r + p.2 ≤ t3

lemma rc24PairTbl_bounds (isC1 : Bool) (r12 : ℕ) :
    let p := (rc24PairTbl isC1).getD r12 (74, 36)
    p.1 ≤ 74 ∧ p.2 ≤ 36 := by
  by_cases h12 : r12 < 12
  · revert isC1 r12; decide
  · have hlen : (rc24PairTbl isC1).length ≤ r12 := by cases isC1 <;> (simp [rc24PairTbl]; omega)
    simp only [List.getD, List.getElem?_eq_none hlen, Option.getD_none]; decide

def rc24C1 : List (ℕ × ℕ × ℕ) := [(0,48,22),(1,25,5),(2,74,36),(3,51,11),(4,40,22),(5,29,9),(6,42,16),(7,43,11),(8,68,30),(9,33,5),(10,46,16),(11,35,7)]
def rc24C2 : List (ℕ × ℕ × ℕ) := [(0,48,14),(1,25,5),(2,38,6),(3,27,5),(4,28,6),(5,41,7),(6,54,8),(7,31,5),(8,32,6),(9,33,5),(10,34,6),(11,47,7)]

def clearRC24List (r tLim : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], rem => rem
  | (m12, n0, dmin) :: tl, rem =>
    match nE rem 0 with
    | true => 0
    | false =>
      let lo := nMax (nS n0 r) (nA r dmin)
      let t0 := nA lo (nR (nS (nA 12 m12) (nR (nA lo r) 12)) 12)
      let m := match nL tLim t0 with | true => 0 | false => maskShift 12 4095 (nA (nD (nS (nS tLim 1) t0) 12) 1) t0
      match nE m 0 with
      | true => clearRC24List r tLim tl rem
      | false => clearRC24List r tLim tl (nXor rem m)

def clearSW (isC1 : Bool) (r rem : ℕ) : ℕ :=
  if isC1 && nL 24 r && !(nE r 28) && !(nE r 32) then nXor rem 2 else rem

def clrRow (isC1 : Bool) (r tLim : ℕ) (tbls : List FinTableU) (mbs : List MiniBS) (rem : ℕ) : ℕ :=
  let r1 := match nL r 28 with | true => subTU (if isC1 then 1 else 2) r tbls rem | false => rem
  let r2 := clearSW isC1 r r1
  scanMini isC1 r tLim mbs (clearRC24List r tLim (if isC1 then rc24C1 else rc24C2) r2)

def checkRemRowsFastGo (idx : BSIdx) (rLo : ℕ) (tbls : List FinTableU) :
    ℕ → ℕ → List BandSpec0D → Bool
  | _, 0, _ => true
  | dq, left + 1, s0s =>
    let r := nA rLo (nM 12 dq)
    match nL r 935 with
    | false => checkRemRowsFastGo idx rLo tbls (nA dq 1) left s0s
    | true =>
      let tLim := nMax (nA r 36) (nS 74 r)
      let tgt := nS (nH 1 tLim) (nH 1 (nS 4 r))
      let (r1_0, r2_0, s0_rest) := subRow0D r s0s tgt tgt
      let isEv := nE (nR dq 2) 0
      match idx with
      | .mk e1 o1 e2 o2 =>
        nE (clrRow true r tLim tbls (match isEv with | true => e1 | false => o1) r1_0) 0 &&
        nE (clrRow false r tLim tbls (match isEv with | true => e2 | false => o2) r2_0) 0 &&
        checkRemRowsFastGo idx rLo tbls (nA dq 1) left s0_rest

def checkRemRowsFast (rem q0 cnt : ℕ) (bsList : List BandSpec) (sps0D : List BandSpec0D) (tbls : List FinTableU) : Bool :=
  let rLo := 12 * q0 + (if rem == 0 then 12 else rem)
  let rHi := min 935 (rLo + 12 * cnt)
  checkRemRowsFastGo (buildBSGo rLo rHi (nR rLo 24) (nR (nA rLo 12) 24) (nR rLo 12) bsList) rLo tbls 0 cnt sps0D

private def SoundMini (c : ℕ) (mb : MiniBS) : Prop :=
  ∀ {r tLim t3 : ℕ} {odd5 : List ℕ}, odd5.length = r →
    (∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) → (evalMini (c == 1) r tLim mb).testBit t3 = true → CoreGoal c t3 odd5

private def IdxOk : BSIdx → Prop
  | .mk e1 o1 e2 o2 =>
    (∀ mb ∈ e1, SoundMini 1 mb) ∧ (∀ mb ∈ o1, SoundMini 1 mb) ∧
    (∀ mb ∈ e2, SoundMini 2 mb) ∧ (∀ mb ∈ o2, SoundMini 2 mb)

private lemma pushB_ok {r1 r0 e24 o24 r12 : ℕ} {c1 c2 : Bool} {mb : MiniBS} {idx : BSIdx}
    (hidx : IdxOk idx) (h1 : c1 = true → SoundMini 1 mb) (h2 : c2 = true → SoundMini 2 mb) :
    IdxOk (pushB r1 r0 e24 o24 r12 c1 c2 mb idx) := by
  have hs : ∀ {c : ℕ} {b k : Bool} {l : List MiniBS}, (∀ x ∈ l, SoundMini c x) → (b = true → SoundMini c mb) →
      ∀ x ∈ (if b && k then mb :: l else l), SoundMini c x := fun hl hm x hx => by
    split_ifs at hx with h; swap; exact hl x hx
    rcases List.mem_cons.mp hx with rfl | h'; exact hm ((Bool.and_eq_true _ _).mp h).1; exact hl x h'
  cases idx; exact ⟨hs hidx.1 h1, hs hidx.2.1 h1, hs hidx.2.2.1 h2, hs hidx.2.2.2 h2⟩

private lemma evalMini_hd {isC1 : Bool} {r tLim r0 r1 km plo qlo dloP phi qhi dhiP t3 : ℕ} {tl : MiniTail}
    (h0 : r1 = 0 → km = 0)
    (hb : (evalMini isC1 r tLim (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP tl)).testBit t3 = true) :
    ∃ k mLo mHi, km ≤ k ∧ r0 + r1 * k = r ∧ mLo = (plo * k + (dloP + qlo - 1)) / qlo ∧
      mHi = (phi * k + dhiP) / qhi ∧ mLo ≤ mHi ∧ (evalTail isC1 tLim k mLo mHi tl).testBit t3 = true := by
  dsimp only [evalMini] at hb; rcases mbT hb with ⟨hmin, hb⟩
  cases r1 with
  | zero =>
    cases he : nE r r0 <;> rw [he] at hb
    · simp at hb
    · rcases mbT hb with ⟨hmlh, hb⟩; exact ⟨0, _, _, (by rw [h0 rfl]), (by have := bE he; omega), rfl, rfl, hmlh, hb⟩
  | succ m =>
    cases he : nE (nR (nS r r0) (m + 1)) 0 <;> rw [he] at hb
    · simp at hb
    · rcases mbT hb with ⟨hmlh, hb⟩; have hm : (r - r0) % (m + 1) = 0 := bE he
      have hdm := Nat.div_add_mod (r - r0) (m + 1)
      change r0 + (m + 1) * km ≤ r at hmin
      have hkm_le : km ≤ (r - r0) / (m + 1) := Nat.le_of_mul_le_mul_left (by rw [hm, Nat.add_zero] at hdm; omega) (by omega : 0 < m + 1)
      exact ⟨(r - r0) / (m + 1), _, _, hkm_le, (by omega), rfl, rfl, hmlh, hb⟩

private lemma scanMini_sound {isC1 : Bool} {r tLim t : ℕ} {P : Prop} :
    ∀ {l : List MiniBS} {rem : ℕ}, (∀ x ∈ l, (evalMini isC1 r tLim x).testBit t = true → P) →
      rem.testBit t = true → (scanMini isC1 r tLim l rem).testBit t = false → P
  | [], _, _, hr, hs => by dsimp only [scanMini] at hs; rw [hr] at hs; cases hs
  | x :: tl, _, hall, hr, hs => scan1 hr hs (hall x List.mem_cons_self) fun _ => scanMini_sound fun y hy => hall y (List.mem_cons_of_mem _ hy)

private lemma subTU_sound {c r t3 : ℕ} {odd5 : List ℕ} (hc : c = 1 ∨ c = 2)
    (hlen : odd5.length = r) (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) :
    ∀ {l : List FinTableU} {rem : ℕ}, l.all checkFinTableU = true →
      rem.testBit t3 = true → (subTU c r l rem).testBit t3 = false → CoreGoal c t3 odd5
  | [], _, _, hr, hs => by dsimp only [subTU] at hs; rw [hr] at hs; cases hs
  | ft :: tl, _, hTU, hr, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hTU; dsimp only [subTU] at hs
    split_ifs at hs with h; swap; exact subTU_sound hc hlen hodd hTU.2 hr hs
    refine bit_ch hr hs (fun ha hb => ?_) (subTU_sound hc hlen hodd hTU.2)
    simp only [Bool.and_eq_true, beq_iff_eq] at h; have ht := xor_b1 ha hb
    have hc' := hTU.1; simp only [checkFinTableU, Bool.and_eq_true, beq_iff_eq] at hc'
    have hU := hasStateU_of_verifyTableUBool _ (List.replicate ft.r 5) ft.cs hc'.1 (by simpa using hc'.2)
    rw [show ft.r = odd5.length by omega] at hU; have hG := lengthen_odds5 hodd hU; unfold CoreGoal
    rcases hc with rfl | rfl <;> simpa [h.2, ht, List.cons_append] using hG

private lemma subRow0D_rest {r : ℕ} :
    ∀ {l : List BandSpec0D} {r1 r2 : ℕ}, l.all checkBandSpec0D = true → (subRow0D r l r1 r2).2.2.all checkBandSpec0D = true
  | [], _, _, _ => rfl
  | sp :: tl, _, _, h => by
    have h' := h; simp only [List.all_cons, Bool.and_eq_true] at h; dsimp only [subRow0D]
    cases nL r (nA sp.p1 sp.p2); exact subRow0D_rest h.2
    cases nE (nA sp.p1 sp.p2) r; exact h'
    split_ifs <;> exact subRow0D_rest h.2


private lemma clearSW_sound {isC1 : Bool} {r t rem : ℕ}
    (hr : rem.testBit t = true) (hs : (clearSW isC1 r rem).testBit t = false) :
    isC1 = true ∧ t = 1 ∧ 24 ≤ r ∧ r ≠ 28 ∧ r ≠ 32 := by
  dsimp only [clearSW] at hs
  split_ifs at hs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have ht1 : t = 1 := xor_b1 hr hs
    have h24 : 24 ≤ r := bL hc.1.1.2
    have h28 : r ≠ 28 := fun h => by subst h; cases hc.1.2
    have h32 : r ≠ 32 := fun h => by subst h; cases hc.2
    exact ⟨hc.1.1.1, ht1, h24, h28, h32⟩
  · rw [hr] at hs; cases hs

private lemma clearRC24List_sound {isC1 : Bool} {r tLim t : ℕ} :
    ∀ {l : List (ℕ × ℕ × ℕ)} {rem : ℕ},
      (∀ e ∈ l, e.1 < 12 ∧ (rc24PairTbl isC1).getD e.1 (74, 36) = (e.2.1, e.2.2)) →
      rem.testBit t = true → (clearRC24List r tLim l rem).testBit t = false → InRC24 isC1 t r
  | [], _, _, hr, hs => by dsimp only [clearRC24List] at hs; rw [hr] at hs; cases hs
  | (m12, n0, dmin) :: tl, _, hall, hr, hs =>
    scan1 hr hs
      (fun hm => by
        have hhd := hall (m12, n0, dmin) List.mem_cons_self
        rcases mbF hm with ⟨_, hm⟩
        rcases maskShift_tb (by change 0 < _ + 1; omega) hm with ⟨j, _, htj⟩
        have hlo : nMax (nS n0 r) (nA r dmin) = max (n0 - r) (r + dmin) := nMax_eq _ _
        change t = nMax (nS n0 r) (nA r dmin) + (12 + m12 - (nMax (nS n0 r) (nA r dmin) + r) % 12) % 12 + 12 * j at htj
        have hm12 : (t + r) % 12 = m12 := by omega
        unfold InRC24; rw [hm12, hhd.2]; dsimp only; omega)
      (fun _ => clearRC24List_sound fun e he => hall e (List.mem_cons_of_mem _ he))

private lemma rc24List_ok (isC1 : Bool) :
    ∀ e ∈ (if isC1 then rc24C1 else rc24C2), e.1 < 12 ∧ (rc24PairTbl isC1).getD e.1 (74, 36) = (e.2.1, e.2.2) := by
  cases isC1 <;> intro e he <;> simp only [↓reduceIte, Bool.false_eq_true, rc24C1, rc24C2, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma clrRow_sound {c r tLim t3 rem : ℕ} {odd5 : List ℕ}
    {tbls : List FinTableU} {mbs : List MiniBS}
    (hc : c = 1 ∨ c = 2) (hlen : odd5.length = r) (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hTU : tbls.all checkFinTableU = true) (hMB : ∀ m ∈ mbs, SoundMini c m)
    (hNotRC : ¬ InRC24 (c == 1) t3 r)
    (hNotSW : ¬ (c = 1 ∧ t3 = 1 ∧ 24 ≤ r ∧ r ≠ 28 ∧ r ≠ 32))
    (hrem : rem.testBit t3 = true) (hz : clrRow (c == 1) r tLim tbls mbs rem = 0) : CoreGoal c t3 odd5 := by
  have he := congrArg (fun x => x.testBit t3) hz; rw [Nat.zero_testBit] at he; dsimp only [clrRow] at he
  set r1 := match nL r 28 with | true => subTU (if (c == 1) then 1 else 2) r tbls rem | false => rem
  set r2 := clearSW (c == 1) r r1
  set r3 := clearRC24List r tLim (if (c == 1) then rc24C1 else rc24C2) r2
  cases hr1 : r1.testBit t3
  · dsimp only [r1] at hr1
    cases h28 : nL r 28 <;> rw [h28] at hr1
    · rw [hrem] at hr1; cases hr1
    · have hc' : (if (c == 1) = true then 1 else 2) = c := by rcases hc with rfl | rfl <;> rfl
      rw [hc'] at hr1; exact subTU_sound hc hlen hodd hTU hrem hr1
  · cases hr2 : r2.testBit t3
    · have hsw := clearSW_sound hr1 hr2
      exact absurd ⟨beq_iff_eq.mp hsw.1, hsw.2⟩ hNotSW
    · cases hr3 : r3.testBit t3
      · exact absurd (clearRC24List_sound (rc24List_ok (c == 1)) hr2 hr3) hNotRC
      · exact scanMini_sound (fun mb hm h => hMB mb hm hlen hodd h) hr3 he

section FinRemSound
variable (h4 : HasCycleGDL [4]) (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
  (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
include h4 hC1 hC2

private lemma subRow0D_sound {r : ℕ} (t3 : ℕ) {odd5 : List ℕ}
    (hlen : odd5.length = r) (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) :
    ∀ {l : List BandSpec0D} (r1 r2 : ℕ), l.all checkBandSpec0D = true →
      (r1.testBit t3 = true → (subRow0D r l r1 r2).1.testBit t3 = false → CoreGoal 1 t3 odd5) ∧
      (r2.testBit t3 = true → (subRow0D r l r1 r2).2.1.testBit t3 = false → CoreGoal 2 t3 odd5)
  | [], _, _, _ => ⟨(fun a b => by dsimp only [subRow0D] at b; rw [a] at b; cases b), (fun a b => by dsimp only [subRow0D] at b; rw [a] at b; cases b)⟩
  | sp :: tl, r1, r2, h0D => by
    simp only [List.all_cons, Bool.and_eq_true] at h0D; dsimp only [subRow0D]
    cases nL r (nA sp.p1 sp.p2); exact subRow0D_sound t3 hlen hodd r1 r2 h0D.2
    cases heq : nE (nA sp.p1 sp.p2) r
    · exact ⟨(fun a b => by rw [a] at b; cases b), (fun a b => by rw [a] at b; cases b)⟩
    · have hre : sp.p1 + sp.p2 = odd5.length := by have : sp.p1 + sp.p2 = r := bE heq; omega
      have h1 : ∀ {c : ℕ} (hc : c = 1 ∨ c = 2) (hv : validH c (sp.h : ℤ) = true),
          t3 = sp.a + (if c = 1 then sp.h / 3 else (sp.h - 4) / 3) → CoreGoal c t3 odd5 := fun hc hv ht =>
        solve_of_bandSpec0D h4 hC1 hC2 sp h0D.1 hc hodd hre hv (by
          rcases hc with rfl | rfl <;> (simp [validH] at hv; simp at ht ⊢; omega))
      split_ifs with hc1 hc2
      · have ih := subRow0D_sound t3 hlen hodd (nXor r1 (nH 1 (nA sp.a (nD sp.h 3)))) r2 h0D.2
        exact ⟨fun hb hs => bit_ch hb hs (fun a b => h1 (Or.inl rfl) hc1 (xor_b1 a b)) ih.1, ih.2⟩
      · have ih := subRow0D_sound t3 hlen hodd r1 (nXor r2 (nH 1 (nA sp.a (nD (nS sp.h 4) 3)))) h0D.2
        exact ⟨ih.1, fun hb hs => bit_ch hb hs (fun a b => h1 (Or.inr rfl) hc2 (xor_b1 a b)) ih.2⟩
      · exact subRow0D_sound t3 hlen hodd r1 r2 h0D.2

private lemma addBS_ok {rLo rHi e24 o24 r12 : ℕ} {sp : BandSpec} (hchk : checkBandSpecFull sp = true)
    {idx : BSIdx} (hidx : IdxOk idx) : IdxOk (addBS rLo rHi e24 o24 r12 sp idx) := by
  dsimp only [addBS]
  refine onNN_ok hidx fun r0 hr0 => onNN_ok hidx fun r1 hr1 => onNN_ok hidx fun km hkm =>
    onNN_ok hidx fun plo hplo => onPos_ok hidx fun qlo hqlop hqlo => onNN_ok hidx fun dloP hdlo =>
    onNN_ok hidx fun phi hphi => onPos_ok hidx fun qhi _ hqhi => onNN_ok hidx fun dhiP hdhi =>
    onNN_ok hidx fun a1 ha1 => onNN_ok hidx fun a2 ha2 => onNN_ok hidx fun h0P hh0 =>
    onNN_ok hidx fun h1 hh1 => gd_ok hidx fun hlive => ?_
  have hr1_0 : r1 = 0 → km = 0 := fun h0 => by simp only [h0, Bool.and_eq_true] at hlive; exact bE hlive.2.1.1
  have hpre : ∀ {c : ℕ} {tl : MiniTail}, (c = 1 ∨ c = 2) →
      (∀ k mLo mHi tLim t3, mLo ≤ mHi → (evalTail (c == 1) tLim k mLo mHi tl).testBit t3 = true →
        ∃ mv, mLo ≤ mv ∧ mv ≤ mHi ∧
          3 * sp.aAff.eval (k : ℤ) ((mv : ℤ) - 300) + sp.hAff.eval (k : ℤ) ((mv : ℤ) - 300) = 3 * (t3 : ℤ) + (if c = 1 then 0 else 4) ∧
          validH c (sp.hAff.eval (k : ℤ) ((mv : ℤ) - 300)) = true) →
      SoundMini c (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP tl) := by
    intro c tl hc htl r tLim t3 odd5 hlen hodd hbit
    rcases evalMini_hd hr1_0 hbit with ⟨k, mLo, mHi, hk_ge, hreq, hmLo, hmHi, hmlh, hbit⟩
    rcases htl k mLo mHi tLim t3 hmlh hbit with ⟨mv, hlo, hhi, ht3_z, hh_ok⟩
    have hres := ((Bool.and_eq_true _ _).mp hchk).2
    have hp12 : sp.p1Aff.c2 = 0 ∧ sp.p2Aff.c2 = 0 := by simp only [BandSpec.resOk, Bool.and_eq_true, decide_eq_true_eq] at hres; exact ⟨hres.1.1.1.1, hres.1.1.1.2⟩
    have hcd : plo * k + dloP ≤ qlo * mv := by
      have hc1 : plo * k + dloP ≤ qlo * ((plo * k + dloP + qlo - 1) / qlo) := cdiv_ge hqlop
      rw [show plo * k + dloP + qlo - 1 = plo * k + (dloP + qlo - 1) by omega] at hc1
      exact le_trans hc1 (Nat.mul_le_mul_left qlo (hmLo ▸ hlo))
    have hhi' : qhi * mv ≤ phi * k + dhiP := le_trans (Nat.mul_le_mul_left qhi (hmHi ▸ hhi)) (Nat.mul_div_le _ _)
    refine solve_of_bandSpec h4 hC1 hC2 sp hchk hc hodd (k : ℤ) ((mv : ℤ) - 300) (by rw [hkm]; exact_mod_cast hk_ge)
      (by have h1z : (plo : ℤ) * k + dloP ≤ (qlo : ℤ) * mv := by exact_mod_cast hcd
          rw [hplo, hqlo]; linarith [hdlo, hqlo])
      (by have h2z : (qhi : ℤ) * mv ≤ (phi : ℤ) * k + dhiP := by exact_mod_cast hhi'
          rw [hphi, hqhi]; linarith [hdhi, hqhi])
      ?_ ht3_z hh_ok
    simp only [Aff3.eval, hp12.1, hp12.2, zero_mul, add_zero]
    have hr_z : (r0 : ℤ) + r1 * k = odd5.length := by exact_mod_cast hreq.trans hlen.symm
    rw [show sp.p1Aff.c0 + sp.p1Aff.c1 * (k : ℤ) + (sp.p2Aff.c0 + sp.p2Aff.c1 * (k : ℤ)) = (sp.p1Aff.c0 + sp.p2Aff.c0) + (sp.p1Aff.c1 + sp.p2Aff.c1) * (k : ℤ) by ring, hr0, hr1]
    exact hr_z
  refine bIf_ok (fun hh2 => onNN_ok hidx fun a0P ha0 => gd_ok hidx fun hh1m3 => ?_) (fun _ => gd_ok hidx fun hh2 => onNN_ok hidx fun a0P ha0 => ?_)
  · have hh2' : sp.hAff.c2 = 0 := beq_iff_eq.mp hh2; have hh1' : h1 % 3 = 0 := bE hh1m3
    have hap : ∀ c tC0, (c = 1 ∨ c = 2) → h0P % 3 = (if c = 1 then 0 else 1) →
        3 * tC0 + (if c = 1 then 0 else 4) = 3 * a0P + h0P →
        SoundMini c (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP
          (.ap tC0 (nA (nD h1 3) a1) a2 (pow2m1 a2) h0P h1)) := by
      intro c tC0 hc hm3 h3t
      refine hpre hc fun k mLo mHi tLim t3 hmlh hbit => ?_
      dsimp only [evalTail] at hbit
      cases hhok : (match (c == 1) with | true => nL 306 (nA h0P (nM h1 k)) || nE (nA h0P (nM h1 k)) 300 | false => nL 304 (nA h0P (nM h1 k))) <;> rw [hhok] at hbit
      · simp at hbit
      ·
        rcases mbT hbit with ⟨ht0, hbit⟩; rcases mbF hbit with ⟨_, hbit⟩
        rcases maskShift_tb (show 0 < nA (nS mHi mLo) 1 by change 0 < mHi - mLo + 1; omega) hbit with ⟨j, hj, htj⟩
        change 7600 ≤ tC0 + (h1 / 3 + a1) * k + a2 * mLo at ht0
        change j < mHi - mLo + 1 at hj
        change t3 = tC0 + (h1 / 3 + a1) * k + a2 * mLo - 7600 + a2 * j at htj
        have hh_ev : sp.hAff.eval (k : ℤ) ((mLo + j : ℕ) - 300 : ℤ) = (h0P + h1 * k : ℕ) - 300 := by
          simp only [Aff3.eval, hh2', zero_mul, add_zero, hh1]; push_cast; linarith [hh0]
        refine ⟨mLo + j, by omega, by omega, ?_, ?_⟩
        · rw [hh_ev]; simp only [Aff3.eval, ha1, ha2]
          have ht3n : t3 + 7600 = tC0 + (h1 / 3 + a1) * k + a2 * (mLo + j) := by rw [Nat.mul_add]; omega
          have ht3i : (t3 : ℤ) + 7600 = (tC0 : ℤ) + ((h1 / 3 : ℕ) + a1) * k + a2 * (mLo + j : ℕ) := by exact_mod_cast ht3n
          have h3t' : (3 : ℤ) * tC0 + (if c = 1 then 0 else 4) = 3 * a0P + h0P := by rcases hc with rfl | rfl <;> (simp at h3t ⊢; omega)
          have h3h1 : (3 : ℤ) * (h1 / 3 : ℕ) = h1 := by omega
          have hkh1 : (3 : ℤ) * ((h1 / 3 : ℕ) : ℤ) * (k : ℤ) = (h1 : ℤ) * (k : ℤ) := congrArg (fun x => x * (k : ℤ)) h3h1
          rw [ha2] at ha0; push_cast at ht3i hkh1 ⊢; ring_nf at ha0 ht3i h3t' hkh1 ⊢; linarith [ha0, ht3i, h3t', hkh1]
        · have h1k3 : (h1 * k) % 3 = 0 := by rw [show h1 = 3 * (h1 / 3) by omega, Nat.mul_assoc, Nat.mul_mod_right]
          rw [hh_ev]; rcases hc with rfl | rfl
          · simp only [beq_self_eq_true, Bool.or_eq_true] at hhok; simp at hm3; simp [validH]
            rcases hhok with h6 | h0
            · right; have : 306 ≤ h0P + h1 * k := bL h6; omega
            · left; have : h0P + h1 * k = 300 := bE h0; omega
          · simp only [show (2 == 1) = false by decide] at hhok; simp at hm3; simp [validH]
            have : 304 ≤ h0P + h1 * k := bL hhok; omega
    refine bIf_ok (fun hm0 => pushB_ok hidx (fun _ => hap 1 (nA (nD h0P 3) a0P) (Or.inl rfl) (bE hm0) (by have hmod : h0P % 3 = 0 := bE hm0; change 3 * (h0P / 3 + a0P) + 0 = _; omega)) (by simp))
      (fun _ => gd_ok hidx fun hm1 => ?_)
    rw [Bool.and_eq_true] at hm1; have h1' := bE hm1.1; have h4' := bL hm1.2
    exact pushB_ok hidx (by simp) (fun _ => hap 2 (nA (nD (nS h0P 4) 3) a0P) (Or.inr rfl) h1' (by have h1m : h0P % 3 = 1 := h1'; change 3 * ((h0P - 4) / 3 + a0P) + 4 = _; omega))
  · simp only [Bool.and_eq_true, beq_iff_eq] at hh2
    have ha2z : sp.aAff.c2 = 0 := by rw [ha2, bE hh2.1.2]; rfl
    have hh4 := bL hh2.2
    have hh2_ok : ∀ c, (c = 1 ∨ c = 2) → SoundMini c (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP (.h2 a1 a0P h0P h1)) := by
      intro c hc; refine hpre hc fun k mLo mHi tLim t3 _ hbit => ?_
      dsimp only [evalTail] at hbit
      set h0k := nA h0P (nM h1 k)
      set hReq := (match (c == 1) with | true => (906, 0) | false => (904, 4)).1
      set cOff := (match (c == 1) with | true => (906, 0) | false => (904, 4)).2
      set m1v := nMax mLo (nCdiv hReq h0k 2)
      set m2v := nA m1v (nR (nA (nS h0k cOff) (nM 2 m1v)) 3)
      rcases mbT hbit with ⟨hm2h, hbit⟩; rcases mbT hbit with ⟨ht0, hbit⟩; rcases mbF hbit with ⟨_, hbit⟩
      rcases maskShift_tb (show 0 < nA (nD (nS mHi m2v) 3) 1 by change 0 < (mHi - m2v) / 3 + 1; omega) hbit with ⟨j, hj, htj⟩
      have hm1 : m1v = max mLo (nCdiv hReq h0k 2) := nMax_eq _ _
      have h2m : hReq ≤ h0k + 2 * m1v := nCdiv_le (by omega) (by omega)
      have hm2e : m2v = m1v + (h0k - cOff + 2 * m1v) % 3 := rfl
      have hh0e : h0k = h0P + h1 * k := rfl
      change 600 ≤ a0P + a1 * k + (h0k - cOff + 2 * m2v) / 3 at ht0
      change j < (mHi - m2v) / 3 + 1 at hj
      change t3 = a0P + a1 * k + (h0k - cOff + 2 * m2v) / 3 - 600 + 2 * j at htj
      have hh_ev : sp.hAff.eval (k : ℤ) ((m2v + 3 * j : ℕ) - 300 : ℤ) = (h0k : ℤ) + 2 * m2v + 6 * j - 900 := by
        simp only [Aff3.eval, hh1, hh2.1.1]; rw [hh0e]; push_cast; linarith [hh0]
      refine ⟨m2v + 3 * j, by omega, by omega, ?_, ?_⟩
      · rw [hh_ev]; simp only [Aff3.eval, ha1, ha2z, zero_mul, add_zero]
        have hcO : (cOff : ℤ) = (if c = 1 then 0 else 4) ∧ cOff ≤ h0k := by
          rcases hc with rfl | rfl; exact ⟨rfl, Nat.zero_le _⟩; exact ⟨rfl, by show 4 ≤ h0k; omega⟩
        have ht3i : (3 : ℤ) * (t3 + 600 : ℕ) = (3 * (a0P + a1 * k) + (h0k - cOff + 2 * m2v) + 6 * j : ℕ) := by exact_mod_cast (by omega : 3 * (t3 + 600) = _)
        push_cast [Nat.cast_sub hcO.2] at ht3i ⊢; linarith
      · rw [hh_ev]; rcases hc with rfl | rfl
        · have : hReq = 906 ∧ cOff = 0 := ⟨rfl, rfl⟩; simp [validH]; omega
        · have : hReq = 904 ∧ cOff = 4 := ⟨rfl, rfl⟩; simp [validH]; omega
    exact pushB_ok hidx (fun _ => hh2_ok 1 (Or.inl rfl)) (fun _ => hh2_ok 2 (Or.inr rfl))

private lemma buildBS_ok (rLo rHi e24 o24 r12 : ℕ) :
    ∀ {bs : List BandSpec}, bs.all checkBandSpecFull = true → IdxOk (buildBSGo rLo rHi e24 o24 r12 bs)
  | [], _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | sp :: tl, h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact addBS_ok h4 hC1 hC2 h.1 (buildBS_ok rLo rHi e24 o24 r12 h.2)


lemma checkRemRowsFast_sound {rem q0 cnt : ℕ}
    {bsList : List BandSpec} {sps0D : List BandSpec0D} {tbls : List FinTableU}
    (hBS : bsList.all checkBandSpecFull = true)
    (h0D : sps0D.all checkBandSpec0D = true) (hTU : tbls.all checkFinTableU = true)
    (hrows : checkRemRowsFast rem q0 cnt bsList sps0D tbls = true)
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hbig : 4 ≤ t3 + odd5.length) (hhi : t3 < max (odd5.length + 36) (74 - odd5.length))
    (hr935 : odd5.length ≤ 935)
    (hNotRC : ¬ InRC24 (c == 1) t3 odd5.length)
    (hNotSW : ¬ (c = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    {dq : ℕ} (hdq : dq < cnt)
    (hr_eq : 12 * (q0 + dq) + (if rem == 0 then 12 else rem) = odd5.length) : CoreGoal c t3 odd5 := by
  dsimp only [checkRemRowsFast] at hrows; set rLo := 12 * q0 + (if rem == 0 then 12 else rem)
  set idx := buildBSGo rLo (min 935 (rLo + 12 * cnt)) (nR rLo 24) (nR (nA rLo 12) 24) (nR rLo 12) bsList
  have hidx : IdxOk idx := buildBS_ok h4 hC1 hC2 rLo _ _ _ _ hBS
  have hgo : ∀ left dq0 s0s, s0s.all checkBandSpec0D = true →
      checkRemRowsFastGo idx rLo tbls dq0 left s0s = true →
      dq0 ≤ dq → dq < dq0 + left → CoreGoal c t3 odd5 := by
    intro left; induction left with
    | zero => intro _ _ _ _ _ _; omega
    | succ left ih =>
      intro dq0 s0s h0s hgo hlo hlt; simp only [checkRemRowsFastGo] at hgo
      set r := nA rLo (nM 12 dq0)
      rw [ble_t (by change rLo + 12 * dq0 ≤ 935; omega)] at hgo; dsimp only at hgo
      rcases idx with ⟨e1, o1, e2, o2⟩; simp only [Bool.and_eq_true] at hgo
      set tgtM := nS (nH 1 (nMax (nA r 36) (nS 74 r))) (nH 1 (nS 4 r))
      set p0 := subRow0D r s0s tgtM tgtM
      by_cases hcur : dq = dq0
      · subst hcur
        have hlen : odd5.length = r := by change odd5.length = rLo + 12 * dq; omega
        have htgt : tgtM.testBit t3 = true := by
          dsimp only [tgtM]; rw [nMax_eq]; exact tgtMask_tb (by omega) (by omega)
        have h0Ds := subRow0D_sound h4 hC1 hC2 t3 hlen hodd tgtM tgtM h0s
        have hmb : ∀ {c' : ℕ} {a b : List MiniBS} {isE : Bool}, (∀ m ∈ a, SoundMini c' m) → (∀ m ∈ b, SoundMini c' m) →
            ∀ m ∈ (match isE with | true => a | false => b), SoundMini c' m := by intro c' a b isE ha hb; cases isE; exact hb; exact ha
        rcases hc with rfl | rfl
        · cases h1 : p0.1.testBit t3
          · exact h0Ds.1 htgt h1
          · exact clrRow_sound (Or.inl rfl) hlen hodd hTU (hmb hidx.1 hidx.2.1) (hlen ▸ hNotRC) (hlen ▸ hNotSW) h1 (bE hgo.1.1)
        · cases h2 : p0.2.1.testBit t3
          · exact h0Ds.2 htgt h2
          · exact clrRow_sound (Or.inr rfl) hlen hodd hTU (hmb hidx.2.2.1 hidx.2.2.2) (hlen ▸ hNotRC) (hlen ▸ hNotSW) h2 (bE hgo.1.2)
      · exact ih (dq0 + 1) p0.2.2 (subRow0D_rest h0s) hgo.2 (by omega) (by omega)
  exact hgo cnt 0 sps0D h0D hrows (Nat.zero_le _) (by omega)

end FinRemSound

-- ============================================================================
-- COMPACT STAGE 4.7: Zero-Overhead Hex-Nat Unpackers & BTree Builder (~4 KiB!)
-- ============================================================================

def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: t => let (l, r) := splitEO t; (a :: l, b :: r)

def BTree.ofListGo {α : Type} : ℕ → List α → BTree α
  | _, [] => .nil
  | _, [a] => .leaf a
  | 0, a :: _ => .leaf a
  | f + 1, l => let (e, o) := splitEO l; .node (BTree.ofListGo f e) (BTree.ofListGo f o)

def BTree.ofList {α : Type} (l : List α) : BTree α := BTree.ofListGo 12 l

def unpackBitsList {α : Type} (bits : ℕ) (dec : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | n + 1, w => dec (w % (1 <<< bits)) :: unpackBitsList bits dec n (w >>> bits)

def decA1 : ℕ → ℤ | 0 => 0 | 1 => 6 | 2 => 12 | _ => 18
def decA2 : ℕ → ℤ | 0 => 0 | 1 => 6 | 2 => 12 | _ => 24
def decP21 : ℕ → ℤ | 0 => 0 | 1 => 6 | 2 => 12 | 3 => 18 | _ => 24

/-- Auto-compute `(ck1, ck0, cm1, cm0)` from `(sp, c, r24, stepT, remT)` for ZERO-bloat infinite chains! -/
def mkInfLink (tree : BTree BandSpec) (c r24 : ℕ) (stepT remT : ℤ) (idx : ℕ) : InfLink :=
  match tree.get? idx with
  | none => ⟨idx, 0, 0, 0, 0⟩
  | some sp =>
    let rA0 := sp.p1Aff.c0 + sp.p2Aff.c0
    let rA1 := sp.p1Aff.c1 + sp.p2Aff.c1
    let t3A0 := 3 * sp.aAff.c0 + sp.hAff.c0
    let t3A1 := 3 * sp.aAff.c1 + sp.hAff.c1
    let t3A2 := 3 * sp.aAff.c2 + sp.hAff.c2
    let c4 : ℤ := if c == 1 then 0 else 4
    let ck1 := 24 / rA1
    let ck0 := ((r24 : ℤ) - rA0) / rA1
    let cm1 := (3 * stepT) / t3A2
    let cm0 := (3 * remT + c4 - t3A0 - t3A1 * ck0) / t3A2
    ⟨idx, ck1, ck0, cm1, cm0⟩

/-- Decode `h` from compact 7-bit `hCode` (`0 => 0`, even `2k => 3k`, odd `2k+1 => 3k+4`). -/
def decHCode (hc : ℕ) : ℕ :=
  if hc == 0 then 0 else if hc % 2 == 0 then 3 * (hc / 2) else 3 * (hc / 2) + 4

/-- Trace one cycle starting at `start` along permutation `pi` (bounded by `fuel`). -/
def traceCycle (pi : List ℕ) (start : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    let nxt := pi.getD cur 0
    if nxt == start then [cur] else cur :: traceCycle pi start fuel nxt

/-- Extract disjoint cycles of `pi : List ℕ` (with known `r` active cycles placed at the end!). -/
def collectCycles (pi : List ℕ) (M : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | n + 1, vis =>
    let i := M - 1 - n
    if vis.testBit i then collectCycles pi M n vis
    else
      let cyc := traceCycle pi i M i
      let vis' := cyc.foldl (fun acc x => acc ||| (1 <<< x)) vis
      cyc :: collectCycles pi M n vis'

def lehmerDec (avail : List ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, w => ([], w)
  | n + 1, w =>
    let len := avail.length
    let idx := w % len
    let (rest, w') := lehmerDec (avail.eraseIdx idx) n (w / len)
    (avail.getD idx 0 :: rest, w')

/-- Unpack a Lehmer-packed `FinTableU` from stream `w`, returning `(ft, w')`! -/
def unpackFinTULehmer (c t3 r w : ℕ) : FinTableU × ℕ :=
  let M := (if c == 1 then 0 else 4) + 3 * t3 + 5 * r
  let head := (List.range r).map (fun i => M - 2 - i)
  let avail := (List.range M).filter (fun x => !(M - 1 - r ≤ x && x < M - 1))
  let (tail, w') := lehmerDec avail (M - r) w
  let pi := head ++ tail
  let actCyc := (List.range r).map (fun i => traceCycle pi i M i)
  let vis0 := actCyc.foldl (fun acc cyc => cyc.foldl (fun a x => a ||| (1 <<< x)) acc) 0
  let freeCyc := collectCycles pi M M vis0
  let c4s := freeCyc.filter (fun cyc => cyc.length == 4)
  let c3s := freeCyc.filter (fun cyc => cyc.length != 4)
  (⟨c, t3, r, c4s ++ c3s ++ actCyc⟩, w')


lemma splitEO_all {α : Type} {p : α → Bool} :
    ∀ l : List α, l.all p = true → (splitEO l).1.all p = true ∧ (splitEO l).2.all p = true
  | [], _ => ⟨rfl, rfl⟩
  | [a], h => by simpa [splitEO] using h
  | a :: b :: t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := splitEO_all t h.2.2
    simp only [splitEO, List.all_cons, Bool.and_eq_true]
    exact ⟨⟨h.1, ih.1⟩, ⟨h.2.1, ih.2⟩⟩

lemma BTree.all_ofListGo {α : Type} {p : α → Bool} :
    ∀ (f : ℕ) (l : List α), l.all p = true → (BTree.ofListGo f l).all p = true
  | _, [], _ => by simp [BTree.ofListGo, BTree.all]
  | _, [a], h => by simpa [BTree.ofListGo, BTree.all] using h
  | 0, a :: _ :: _, h => by simp only [List.all_cons, Bool.and_eq_true] at h; simpa [BTree.ofListGo, BTree.all] using h.1
  | f + 1, a :: b :: t, h => by
    have hs := splitEO_all (a :: b :: t) h
    simp only [BTree.ofListGo, BTree.all, Bool.and_eq_true]
    exact ⟨BTree.all_ofListGo f _ hs.1, BTree.all_ofListGo f _ hs.2⟩

lemma BTree.all_ofList {α : Type} {p : α → Bool} {l : List α} (h : l.all p = true) :
    (BTree.ofList l).all p = true := BTree.all_ofListGo 12 l h

private lemma all_app {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp [ha, hb]

def unpackModList (b : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, w => ([], w)
  | n + 1, w => let (rest, w') := unpackModList b n (w / b); (w % b :: rest, w')

def unpackChainsMR (base : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | n + 1, w =>
    let len := w % 7 + 1; let (idxs, w') := unpackModList base len (w / 7)
    idxs :: unpackChainsMR base n w'

def mkFTU (c t3 r w : ℕ) : FinTableU := ⟨c, t3, r, (unpackFinTULehmer c t3 r w).1.cs⟩

def decH1 : ℕ → ℤ | 0 => 0 | 1 => 2 | 2 => 3 | _ => 6

def unpackBSCfg (n w : ℕ) : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ) :=
  unpackBitsList 27 (fun v =>
    let a1 := decA1 (v % 4); let v := v >>> 2; let a2 := decA2 (v % 4); let v := v >>> 2
    let p11 := decA2 (v % 4); let v := v >>> 2; let p21 := decP21 (v % 8); let v := v >>> 3
    let h1 := decH1 (v % 4); let v := v >>> 2
    let h2 : ℤ := if v % 2 == 1 then 2 else 0; let v := v >>> 1
    let tpl := v % 32; let v := v >>> 5; let hs := v % 8; let v := v >>> 3
    let m1e := v % 2 == 1; let v := v >>> 1
    (a1, a2, p11, p21, h1, h2, tpl, hs, m1e, v % 4, (v >>> 2) % 4, (v >>> 4) % 4)) n w

def unpackBSMR (slTbl : List (ℤ × ℤ × ℤ × ℤ))
    (cfgs : BTree (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ))
    (ao : ℤ) (ab : ℕ) (p1o : ℤ) (p1b : ℕ) (p2o : ℤ) (p2b : ℕ) (ho : ℤ) (hb kmB : ℕ)
    (d1o : ℤ) (d1b : ℕ) (d2o : ℤ) (d2b : ℕ) : ℕ → ℕ → List BandSpec
  | 0, _ => []
  | n + 1, w =>
    let a0 : ℤ := ((w % ab : ℕ) : ℤ) - ao; let w := w / ab
    let p10 : ℤ := ((w % p1b : ℕ) : ℤ) - p1o; let w := w / p1b
    let p20 : ℤ := ((w % p2b : ℕ) : ℤ) - p2o; let w := w / p2b
    let h0 : ℤ := ((w % hb : ℕ) : ℤ) - ho; let w := w / hb
    let kmin : ℤ := ((w % kmB : ℕ) : ℤ); let w := w / kmB
    let sid := w % 44; let w := w / 44
    let dlo : ℤ := ((w % d1b : ℕ) : ℤ) - d1o; let w := w / d1b
    let dhi : ℤ := ((w % d2b : ℕ) : ℤ) - d2o; let w := w / d2b
    let cid := w % 151; let w := w / 151
    let (plo, qlo, phi, qhi) := slTbl.getD sid (0,1,0,1)
    let (a1, a2, p11, p21, h1, h2, tpl, hs, m1e, s1, s2, s3) := (cfgs.get? cid).getD (0,0,0,0,0,0,0,0,false,0,0,0)
    let (nB, g1, g2, g3, m1, m2, m3) := getTpl0D tpl
    { aAff := ⟨a0,a1,a2⟩, p1Aff := ⟨p10,p11,0⟩, p2Aff := ⟨p20,p21,0⟩, hAff := ⟨h0,h1,h2⟩,
      ra6 := (a0 % 6).toNat, ra12 := (a0 % 12).toNat, rp1_6 := (p10 % 6).toNat, rp1_12 := (p10 % 12).toNat,
      rp2_6 := (p20 % 6).toNat, rp2_12 := (p20 % 12).toNat, nBands := nB, hs := hs, m1End := m1e,
      g1 := f3N g1, g2 := f3N g2, g3 := f3N g3, m1 := f3F m1, m2 := f3F m2, m3 := f3F m3,
      s1 := toF4' s1, s2 := toF4' s2, s3 := toF4' s3, kmin := kmin, plo := plo, qlo := qlo, dlo := dlo, phi := phi, qhi := qhi, dhi := dhi } ::
      unpackBSMR slTbl cfgs ao ab p1o p1b p2o p2b ho hb kmB d1o d1b d2o d2b n w

def unpackCfgTbl (n w : ℕ) : List (ℕ × ℕ × Bool × ℕ × ℕ × ℕ) :=
  unpackBitsList 15 (fun v => (v % 32, (v >>> 5) % 8, (v >>> 8) % 2 == 1, (v >>> 9) % 4, (v >>> 11) % 4, (v >>> 13) % 4)) n w

def expandM6 (step base mask : ℕ) (mk : ℕ → BandSpec0D) : List BandSpec0D :=
  ((List.range 6).filter fun i => mask.testBit i).map fun i => mk (base + step * i)

def mk0DFromCfg (cfg : ℕ × ℕ × Bool × ℕ × ℕ × ℕ) (a p1 p2 h : ℕ) : BandSpec0D :=
  let (tpl, hs, m1e, s1, s2, s3) := cfg; ⟨a, p1, p2, h, tpl, hs, m1e, s1, s2, s3⟩

def readSubGo (dec : ℕ → List BandSpec0D × ℕ) : ℕ → ℕ → List BandSpec0D × ℕ
  | 0, w => ([], w)
  | n + 1, w => let (xs, w1) := dec w; let (ys, w2) := readSubGo dec n w1; (xs ++ ys, w2)

def readSubMR (dec : ℕ → List BandSpec0D × ℕ) (on : Bool) (w : ℕ) : List BandSpec0D × ℕ :=
  if !on then ([], w) else readSubGo dec (w % 63 + 1) (w / 63)

def cfg6Tree : BTree (ℕ × ℕ × Bool × ℕ × ℕ × ℕ) := BTree.ofList (unpackCfgTbl 154 0x21a2c068051a01c81c2e2a8430b0122334218486d102942b4078588d105a1027e164891089b53b22664434b013e132800dc6d086211144024021a10921442288c510019a0920028c8cc08a10430288411a059038682a804480c913342104428e86c0023224f491e9da0042a7a5050a85a13d82388451e80a12480365028c99100c2a56841211d113c82690408a89a013941440e9a89bd3a2c644489109a20a2818d411096210c864688cca9996114444846d081c102420a54c488d91096a7240c48821501227704e8901920b2008d009a8511132224884910111022046840c889c23b2626806c80995037a68500d209900328466025b02163920124c0d000b5092002400ce19910b2226648cd1a143b6a46800c80db4136826800da81a0133016d)
def cfgMTree : BTree (ℕ × ℕ × Bool × ℕ × ℕ × ℕ) := BTree.ofList (unpackCfgTbl 36 0x2d610b02308faa0f54408053089aa18c205a833500aa035402289101faa0100498411606aa104066a8c550aaa04c22180125834b144022a8135086a08d401a84308061)
def cfg9Tree : BTree (ℕ × ℕ × Bool × ℕ × ℕ × ℕ) := BTree.ofList (unpackCfgTbl 53 0x49c34145068e148a1914923ae880c891ae8386870d261a163055c8e88129827300e6a28e1d701c3011c228c06190aec544820f0510aa24723f6b88d120c3035c068c45701a2c7442e88dd120a30146668905705a3015c0a881d110a21144268815180a2)

def u0DChunkGo (r : ℕ) : ℕ → ℕ → List BandSpec0D
  | 0, _ => []
  | k + 1, w =>
    if w % 2 == 0 then u0DChunkGo (r + 12) k (w / 2)
    else
      let w := w / 2; let pm := w % 63 + 1; let w := w / 63
      let (l0, w) := readSubMR (fun w =>
        let cid := w % 154; let w := w / 154; let hc := w % 83; let w := w / 83; let a := w % 414
        ([mk0DFromCfg ((cfg6Tree.get? cid).getD (0,0,false,0,0,0)) a r 0 (decHCode hc)], w / 414)) (pm.testBit 0) w
      let (l1, w) := readSubMR (fun w =>
        let cid := w % 154; let w := w / 154; let hc := w % 83; let w := w / 83; let a0 := w % 414; let w := w / 414; let mk := w % 64
        (expandM6 6 a0 mk fun a => mk0DFromCfg ((cfg6Tree.get? cid).getD (0,0,false,0,0,0)) a r 0 (decHCode hc), w / 64)) (pm.testBit 1) w
      let (l2, w) := readSubMR (fun w =>
        let cid := w % 36; let w := w / 36; let hc := w % 83; let w := w / 83; let dp1 := w % 128; let p1 := r / 2 + dp1 - 118
        ([mk0DFromCfg ((cfgMTree.get? cid).getD (0,0,false,0,0,0)) 0 p1 (r - p1) (decHCode hc)], w / 128)) (pm.testBit 2) w
      let (l3, w) := readSubMR (fun w =>
        let cid := w % 36; let w := w / 36; let dp1 := w % 128; let w := w / 128; let hc0 := w % 83; let w := w / 83; let mk := w % 64; let p1 := r / 2 + dp1 - 118
        (expandM6 3 (decHCode hc0) mk fun h => mk0DFromCfg ((cfgMTree.get? cid).getD (0,0,false,0,0,0)) 0 p1 (r - p1) h, w / 64)) (pm.testBit 3) w
      let (l4, w) := readSubMR (fun w =>
        let cid := w % 53; let w := w / 53; let hc := w % 83; let w := w / 83; let dp1 := w % 128; let w := w / 128; let a := w % 414; let p1 := r / 2 + dp1 - 118
        ([mk0DFromCfg ((cfg9Tree.get? cid).getD (0,0,false,0,0,0)) a p1 (r - p1) (decHCode hc)], w / 414)) (pm.testBit 4) w
      let (l5, w) := readSubMR (fun w =>
        let cid := w % 53; let w := w / 53; let hc := w % 83; let w := w / 83; let dp1 := w % 128; let w := w / 128; let a0 := w % 414; let w := w / 414; let mk := w % 64; let p1 := r / 2 + dp1 - 118
        (expandM6 6 a0 mk fun a => mk0DFromCfg ((cfg9Tree.get? cid).getD (0,0,false,0,0,0)) a p1 (r - p1) (decHCode hc), w / 64)) (pm.testBit 5) w
      l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ u0DChunkGo (r + 12) k w

private lemma hbase_4 : HasCycleGDL [4] := hasCycleGDL_of_verifyTableBool [4] [[0,2,3,1]] (by decide) (by decide)
def slopeTbl : List (ℤ × ℤ × ℤ × ℤ) := [(0,1,0,1),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,1,4),(0,1,1,5),(0,1,2,1),(0,1,2,5),(0,1,3,1),(0,1,3,2),(0,1,5,4),(0,1,6,2),(0,1,9,10),(1,1,6,5),(1,1,13,10),(1,2,3,2),(1,5,4,5),(1,10,17,50),(2,1,2,1),(2,1,12,5),(2,1,13,5),(2,3,12,5),(2,25,17,50),(3,10,17,25),(31,15,8,3),(31,25,64,25),(31,50,32,25),(31,100,16,25),(37,15,236,75),(109,150,29,30),(109,150,293,300),(109,150,299,300),(161,75,209,75),(182,75,61,15),(191,75,46,15),(209,300,257,300),(218,75,58,15),(218,75,287,75),(218,75,293,75),(218,75,299,75),(221,300,281,300),(239,75,287,75),(239,300,287,300),(251,75,293,75)]
def bsCfgTree : BTree (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ) := BTree.ofList (unpackBSCfg 38 0x122431a4448634c7440a88e8815075102a0aa20540d010a082158f11a4b1e0146634428ec680d198d08d102a22486340544d491a158d239231a10a205411440a80a881501d13521ba26a413440a880918d109231a402463433440a806881501d102a1ba205404c30a002021401008280a0112020022402004480d008280000050 ++ unpackBSCfg 38 0x15102847640248f0904484900920120024044004424800880900108d105083a205880c804905100910a201200806a0c5440a00e881410320120365024430804885900910c24117ba26a401440a98a89a921a3b1a63466340a8cc68828da90bd102a0a208d010411a18a88151342b1e4147634c28cc6909218d31d13520aa26a4 ++ unpackBSCfg 38 0x630b5063a20584ec800881100110a2002408500405440089a14088530b5002616a043110662288140340350274400447440a03a881401510522145028f7440a881220010d28024144004409000826881410244199ba2050405106681940a045100210a205004cd0008920010451028882080042c80440a8816102201263a2050 ++ unpackBSCfg 37 0x4724004f7440a119100910120124024024c5440b1112001133200210a20a1374500101900111c441980a2004849000819b11431d105200a20a4c5441426e8816055105088a20a18d0a0480d94089133010c0440244490042099808705100268a20a404c24a1a28801305105202650244c88008912001055100202a20a1)
def uBSP := unpackBSMR slopeTbl bsCfgTree 0 22 2 26 5 25 17 34 76 111 114 1 113
def uBSE := unpackBSMR slopeTbl bsCfgTree 53 197 2 300 5 300 17 93 39 111 260 189 301
abbrev OkBS (l : List BandSpec) := l.all checkBandSpecFull = true
abbrev Ok0D (l : List BandSpec0D) := l.all checkBandSpec0D = true
abbrev OkTU (l : List FinTableU) := l.all checkFinTableU = true
def bsH0 := uBSP 18 0x3c162d8256f59e0a922d1962e5f95d7fe31aefbb58066a90b9014262e4f1f9fa3419544dd68afd93e70bb0a685eea939e2bdbdd00ab0bf16354f827311acdf824845f209e552b5dca637c2fdb739912e8816384f6286ba2266c46810ab6281e0dbe416a77d60f7299267de0b4ff4ac51c1771d2
def bsH0Tree := BTree.ofList bsH0

def bsP_0_0 := uBSP 29 0x2f27a8c0806640df6dd68a695b41e2d1cf28fef8c14dafb5bb77cb59cc461d0ead4ddc5765c0956e9c7248c19d1043e5c13c62520cb063a9c27ab0b5aab6fb3ba87340c1634c944cec26a54760c87e61cdd6b82285a7f49d6f2e5dba4a34df957539735d2ff1de2383efd511857e6d06507ff0dc9dd168be1dd596a479a0c0be3e257a448ab21b5850d9ecf43250663a32cb5d23fd5dae33795c553239352eed6daa5530456713dff9790c182fc3cc0b70d06c8871143e1f84572
def bsP_0_1 := uBSP 29 0x23621e03e5e6f79da7fc0f9f97ab7070d1dae1d7bb95970606c334bb0718ce904d95a7d63f868b380310e3435411b547bf3ecb548b6418aef66cc8f38c6805cb023fe2acd1773f3d52efa5729cdd60f0de0bbcc0c0c8b4d776598db43e1eb68c17ba644c97a99b238c36d0412a2e8d1e94d1631563a486736a237ac1449c50be79b2869b71663073b415283ec447839f6e990a4c974cceaf51564670dc27acf9e4e69f4a769af9dbb383f51c41e78f9f341d6d9943c924fe6aafc
def bsP_0_2 := uBSP 28 0x5f168f47202ce1ce1eabd14de7e17ff30c676b1d566eeada7bf40d94e7097b327c065159b8183553cc0bdf14a34e349881f9b4c4313310939c3248a295c73af22cbd80841e688d2736377533615c340c0eb26741cba5bf011b5816327a51b115a54fef6abc29385e1cae2433c203c472e26a699376902c5f761b3ec663000cd739d61dcd807535c5989b43b3b6f5ee1b88ad4670fd5b1534163b42cf88e4cf8c566079aba047c2e505f50a8bd528b831de5a620a
def bsP_0 := bsP_0_0 ++ bsP_0_1 ++ bsP_0_2
def bsE_0_0 := uBSE 24 0x9b20d0965d51737ae5f185a998aba68edde0e5c67f52ffca7659007629ccca3e9545694a13dc33878c19e5a8bc28599a57f5955e9ccbc801f3477c7250ac55396bab7329abaac5b576b7528850f7291e263d60b0ccd120995ad357df70a95e1d0d7ec0d8d95761feefae3ce5e56efa1cdef2b1ded552b8a99503af8044262f1ff3f63eec1f5964f9da90327f0a86626611a77c53feb7124001a751cf7e7daf3dfb8bec7e13b9933e4ffee46adaf03ec052c926676ab244b82ea8c3079c69fdf11af1b
def bsE_0_1 := uBSE 23 0x5619da1684341d27ccefedef75f0f82a200947d4b384446938483b7acb488334630dd59052ffeecac0886300679b6a5850b0ba573929873d327a8d7113bdb2c5f4a42e7773c014a27f414d190816888ef4395a1d9b1771fae476a1239805d15e257610676f971d2e352f35c8233ed8d613cb2aff2bbd405da32e21cd7c482faa22545ba96143111df59e24d13e0184c7509c8c936450fc1e4e3a9347b5fb3b069a5fcf1408e9c97753f0b1978167077a956cde8d057d7a6d4e1d4
def bsE_0 := bsE_0_0 ++ bsE_0_1
def bsRem_0 := bsH0 ++ bsP_0 ++ bsE_0
def bsP_2_0 := uBSP 30 0x43c211dfa64da2b04eb9fb3cab1b2e1e030e400122135f06256e8b1db0b145a46a376188e3a2bbf74d446495d96a17a85fa3a370acf97fded31d4e2f5f3b9db5fdcf52d834674667cbb0b450fba6951571cd5c904aa6d258f4a60532864552aa78d4e7bf300e4e5d0cab37f8551356efd0f9526adc10963ba53daae237030418092d9a31ce919672eb8553cbd54a09a23e5320d5ff440bf0ece0cbbd111cde38b7489a4c9610603dd844cbf19be1e2a14a919359f5b3d997471c0b8d626749a69e
def bsP_2_1 := uBSP 30 0x422de5bedc32139593434b2ff9c2cd516c5644d034694308f76c2a5b4420559621abf50000871a8e6f21f0fa11cf0c6cb3341d653570476d46d67e75a3bf7366db7ab5c181f80d37f2316a21fe1fc0159e8e1c41dc3a1f371a0bc91e0d02796f8d9bde29a870414eff2b0511e76286608eb775db58d851a1ec1d90942f80ed46c1e5664081d8090de2295f241132af9491ebea43fb870a5d4e3cd00cd2d47ebf9cf97582317c1ce768dbd9af12127783c2ef4036dea23a5bc27cf571f524762322
def bsP_2_2 := uBSP 30 0x2ef041b9ed18ca5404a77cf3e92a607443ff7781290bb03c657e847dfe1666db864a39b6f29dda57fe94cbf5337531fc8e19c1db660f500024b83a3cf7a6e949fffa445fac92db344405cb87c2ffeb337561dd2c573bee1225fc72f8ddce1f793c9b360c9abc106561db398f89b7e79e015cd8e0e3dab69777eb12c2b7a38638f0f3272589e2599111df0ff620dff6e26095eb252c5876e6e790a4e6cf7ae215ad4f67eb5dea2b7a9cc4b97a2e4ae311610769db1dcc5e0dc303bfd00e71ea4464
def bsP_2_3 := uBSP 30 0x54c17c9e2578c74d511aa519add63f351b144107b38754f499ac7d46751a7323332e1305cc30e33a070eb9e7c495fede99d27e7e0ae8b01eab6fd1461ec2dcd098b2f06a476408c711822d90faaf7398b62cc222d3b586c01335e854d5c848b7c3132e6ad40d760fb8501bc65596208a3b8eea2cb62a40035090fb7104867dd82111efc0e568fae0b9cac8afd6219200e9f561c7f25845b57137d45c22183a84a99adf26584da9b1f153503870f498f80076aaeedcaf2543540d59933f90bc267e
def bsP_2_4 := uBSP 26 0x15420a370933daa7dc7778d7a66e3cfbfa646212fcfcab844184014169b1af56bd94f36984cbf173b903613fe4fc960bc220cffc4316bd76f96b6b841479393503525e48f006087da07b0b469c8b02766343e2d14a535838abb768eb784e4e3f68c943792554c0d10a327519be50726a942a5bedf80d594a4a2c15170eddd3ff8f12e84df88ac34c51ed812261696c942802710e29466ca6a38a9f179ccf4629fa70856eba344ea
def bsP_2 := bsP_2_0 ++ bsP_2_1 ++ bsP_2_2 ++ bsP_2_3 ++ bsP_2_4
def bsE_2_0 := uBSE 32 0x1cb152536110c7bdbba0857a77003b858b7acf6549b7f8d2703636372151dfffd862d22d3252efe26906f6f44e706ff18d5446474ebf93a35e97d9bb8194b503e96e7f8c36970f8513b3b8a3bbfdf8ceae5979d0aa517feccf5c4ff89a7df0137e67543f2fe571dc960651c8c6734dd81151e84538e052f2be53e1e546559c59e88d0ee4875170e9a85b963c6f1beddccf58b119fca915b194a0cdd704f4fb1234a4f7389cc5bf2fefafb9fabfa6b304fd37da55f41fc0168314f4e3e59624502e422810c5cc79e822d3bd20c4b29202ddab1798d2996c5d4c31994091ecfc03c418548c6a0312d3e785b3b60b71abeb2a16f83adaaf65e4e8768de2a901c6fa29cee2d
def bsE_2_1 := uBSE 32 0x1f592cc583d55172226ff944a2690b0884e960580bf52e8db97f338c39c6c10977424938cd70b977dcceaf2b99f415716d2446924b98beb45a257a231e855b24243413c0adec9aa880754bbc22eebe50168ad1c1bfeb92be6e48efa9960b9d559c4c1ff5c7729753db5b923201c6e3536b48e9376366699ac2a25f5c6f9b189816de713eae960740466b543838f0f3f34ea4a335bb17be90e7f1c0dc0a49ecc05d30fa1bf90a3d906b91355329640c62f8e4a3539132eac6ba8afe993922b6ce3ff443c199647144afaddebd93d9688ccdc44d44f58e4990a5bff9eddf956e7570408ae4cb2d057a25e196b6417fa291918d9d6f1af16f508c695af2294d1b334013148
def bsE_2 := bsE_2_0 ++ bsE_2_1
def bsRem_2 := bsH0 ++ bsP_2 ++ bsE_2
def bsP_5_0 := uBSP 29 0x3736790fc3ff272e41f291cd0dabd4dfaa12051fdbca0f3eeb87af872f9b1a7f8346a8f11dabab4546160bc0c50a17ba6889ffb9e01935155fcee18dbebe28170a0f68dad02e8d579fb284927f05186a19b82a83d9ccf1072a0d1fb36701fb7bbbf5f95dd635fe1d37ede90c5f8b5cefde211fd60dbb908030971e2eebf8026c40e4393b4fa0e058dd221c17c9fad6809635c25bcd0ef5a6353703d756aec13c9b234f453731f88431d844536f226b9bb0182b54447d46272122e
def bsP_5_1 := uBSP 29 0x46b2ab0f89c26e89e47214b27aa68795a96741e57471a5258c7f1ab7f5bb89789eda3f8ea19e0ed1c67b44c8ebf4216273112fbfbffca75edde67c1d51a3d9a8f152934c5bf979ad82563537eb2f71982fc7d13cea4f5e58fd4627d567b87d381e70f6991b54bbd0219afabaf6a9d297a850206842b86b45e305d38537cf010529387278e4b4d0192eb4892b99e3b755d74c841c925ea549abaa746c1db93bc0ecc0b52b31840c0fdf7b854283a16a82386ee371717faa2de958e
def bsP_5_2 := uBSP 28 0x64acff8bdf2a093ce38566501f94b68b20897c5a064e9ef34f85d46ba81f001860dbf13cf8907cb54f4714661cc013438df777869e83e2e63d37f78c64ce35d6947103ebd043dc1c3a555441436892037103bc60486f842cf66d98120f71f5b835bf736b30b6844a225cce813b0784de8f64f5e41b779eb2e1d8538b1e19e680a1bcd95b48c40edcd8b631e8856e1ec16b485096186358fba40767cdf88e4e0a4bfd81bbfa4e1e133204f68cffb3d2a634b4e83f
def bsP_5 := bsP_5_0 ++ bsP_5_1 ++ bsP_5_2
def bsE_5_0 := uBSE 31 0x30d5008b1fde0c59d5ae6d1c50ac2e76e78b5309ec47f2f35f5f6985283faf67ddd449f2ea701fa918e2227f56626482d3a9ff6da15586b152a5fd027bfc387793a7ad9d30bde0eddebf734b53306dcd3726e3869e6d0829c171b632dad16cd9b2bfd05713c62cfebd38ca26927c8c2f000d6c525121c051471a1df62745d8a166a827d53bec2119c626632e29d26ff65cb8bcd5029401d6d07963bc7ec13483a7d9a678820e81be22e876f09c9ac1b709bf542b1050b4316269b48ffd5b37c111bff6a195885827e42e146923321792310e574e2ea1b9201301cb057577eccb55f197639f859347e3531fbc2ce443391dd07f9ca2a0a9a1c9de04b
def bsE_5_1 := uBSE 30 0x1af0a8dd930ed5c1e48cfda400e1a42bcc64c3e2b72f391821b6021b63b0fc2c3926e15cce261287e8af63e2cafdde615ef138cf68d7afcd59d7de923bf1aadbc28d6026865cf7259b055d6854b90c5fc7f45d201e2a247fe32ead07392b1f3f592091e9c49d92a143374ed0c4c71a5aafc491b6d46066ad986eedd9bd3df6563fe4eb012f1fff6a7d012349a49d8f7b0794f81ee05a3f02d3cce4a2d898996ab46fbf07a4ccc37db1a4e460de6d9a2446d6f67bb2b963e890480894df575196baa15aa52ce9d97e91cbd0dbc7b222eed63daaa7c4e1951297f5cce817dbaf8558d6007edfb19d4bf274044a078a9359a6a9709
def bsE_5 := bsE_5_0 ++ bsE_5_1
def bsRem_5 := bsH0 ++ bsP_5 ++ bsE_5
def bsP_7_0 := uBSP 29 0x331429f68f159983d1426f2155b71e4b15f160b7dafa8a0e7318ecb3ae3079f3cd667ddd5d0ed5a86817fd19dc5eff3972d91cca16ed3cec1bfd431813fc51e05bf341072a9b75fbf9e6efac99a680aff2e9812e647283c873f8ba1754e7a26de2b8f11b19ed51d771cfde8003d8166f7676e7f9638bd3ef34f1d1dc7ced7ef77173d0a446fe738eec4e2d12d96fd89835a99f7967e9e97336b68f90a7eaf621ba6ce857875f6b9d0f91ef1e8f96e1a7ce88c94887a3b6f9169a6
def bsP_7_1 := uBSP 29 0x4a9f2c31f4e632132d254e94e7a89efd9a2dab8902a02802b04c139432e65f2ff18e23f72c1e158762034a37a528e910a5febbaac5d7f867339cc677949b9c95b092dd99a39f6943c099ba02f67282c282f4ad0981d04bdbe9b0d9d2597bdd6a39f35bfa986a75526284637b9097778b8231489cc5c1ff4ea6ae6994d9745d77caa759065bc9158e82f0198fe05f03dc32739a5e87b375fd2602c54aee3254e888e059a441dd057b1b436c7e70d2f0319b4fc09c37229fe8819e2
def bsP_7_2 := uBSP 28 0x64acffaeb2db9653faad91c70340fc6505414bfbf66f9e787cd0e2b5583c9441add61f4ca83cd50606febaf3f92b29790537529ed45efa526d8edb742931f5783fb700c3f25a54e24be486d566a280ed11e0add3d4bb65d3c6ab7a81fc5c5feeef9c6461c456c8c8ec5196c66ec98ac3e399d0bbf0acbbf8ffbc291328f0ffa4c1d6f7daf3740c4d9e90d2143f9301d8e18cbd9b52c12c1a026a4b005e509b99a5a3034e1fec4f5b4c1093767e0aec9d3ea0155f
def bsP_7 := bsP_7_0 ++ bsP_7_1 ++ bsP_7_2
def bsE_7_0 := uBSE 28 0x17eb4e9f7cf58a2e3180db430fdb7c2ed3dd1151c32d5ab5716386781806a4af35f05fd99080692af49f6c1b405956512e44b48cd663c6e58a178f20b644b0d33f4777453259f941ef5583b60f61a7ce2147520a70b6313f80e4259f508bf6c7238fd6e44988fe31c88010233bf232b6a57e5d6f18da4394dc19e89a7a4b0f369d36336ced8bbc0ac26c27a241e9c750b63a7810bfbc0d209421d5c1d054719d434038c4d118f5d59958f346cfea3cd43e262ff94f196b4fff76e2e1751c54066fe3a0197e8f36c9ddf120e3eb04416727353a61b7d912115b1670cb1f972a87f3ee10
def bsE_7_1 := uBSE 28 0xb49eb0a1f940879e168a31b3c4bc1058805ae3a0ee28f3344948f99c9fe4beead15c0d9adcaf23a22c27167b132df2a720be3566d7a973f5c70eedf248f430ac6f8a573adac4090597d7dd3fa6432e03f25a33d988fd4215ec2b9c64adb420e196a246fd5acb5dba46923777c5a02b284b8c987cf0c8051f98e184505f051af14ff1aa5f70a1c97a33bb7afe1ec95e4bfe1592eb4bc7d461c1db040a1843480b148b11b57bb5bb3e0e92608ba0eecb7feb2f383ab6dfb13ff62c7853907bd178e882b52b5b989a36d858abb08e65d3226892681a29f9ffca590b8c92f598b2f6e4f13a
def bsE_7_2 := uBSE 26 0x48d8a4557f3b854a2f04943f5f67204d273f04e0da81bc2b07f0ed9dbd035375d5d17e9eed24a91db194b7cefe0253eb019960f07cc2cc1f0e8f713078b2f494f59c9fb9bff4a87a9cc134a1d1d4310ebcfec2d4122b225e1c104326213136213df9a764608cd990d772932845682f991b02d17343af87b30abb917cd0feaa27a02c53b657ed3b4c951f4da4bdcd3fa0fe728691ceaf87501b4e1cb4fefec659a075d9e7d93ed9d0925ddf98d4756ab6014452c93b2c5d7b0bbb2a4d159d712a89f7b863d718d4c0ef5d2cda8239a2b06b935e
def bsE_7 := bsE_7_0 ++ bsE_7_1 ++ bsE_7_2
def bsRem_7 := bsH0 ++ bsP_7 ++ bsE_7
def bsP_9_0 := uBSP 28 0xce604a23e5dca5c4ddc1bd04cf4495950133d1f8e578bbe640b9ae0029d3d84b69658d38188a3107c6754b42757d4afe9c097197d93dcbfd9fc2ee61a09440592e80d13b688a9f07dacd334e0849c3f559b486c2329685c9a2dad8bf1c45ef0f2b4f12e045d0440081823570ebec0fa7ec755af105efdb17cae2cd480c2110b42774db2b12ea7b63c71ceb8557a23664a98e8b9f46670a0415ea32776b7118a943239c2416249d6610f0147f258d6e7d7412f072
def bsP_9_1 := uBSP 28 0xc940fe4bca6588b0417a7c6de23841921ba982a0d4f893ae8267febe16d6c4d43882a1b43dc391a623069b7caca6ef2b4f889473cf98505de06b4bc2ec3e0511cf84d9e34ffc818d470520954030982ca105bbb56a5a2105c0a0df493033963bc25ed298230e010b4113abfc5f059386c2e5f83777b4fe3340b9330bc21fbea425fb16bcdcba8b93c35515cdd6b7940dacaa3d79a61af995c07716509f869282d5b8f8281798a5f1be41f8fd159de6f67ac66a2b
def bsP_9_2 := uBSP 28 0x80cea00497202a01873a4f966cfd93529198914577d697f4ce7abc6bf9d7799b6fdc8dbc43861cacbe504d9b338746e4a93dda1f386c6f53671a1a949efdb11b3691ba5d67dffc22aac512f384afe9a787dc406f118b33e1aef62bb416f63296e8e063447d6542a82eed777069955354e18bc9eb0d5bbc1baf4fb38c6aad1642d504a9f36a3fda9944642a73b352b7e8113e145d8af55b6bc121bc5c8ea1663db9b9a46004d8a84b611f9c0ff2182417c21f00e1
def bsP_9_3 := uBSP 26 0x104cf83282f723b0eaa0b58747342a17696093dd014e6ffbb35561b2b8cabc6b5f649f82926cc61c259006da9aaee99ddc33f0c1d760a8dea6525f573c36c012af9bab58f94f9ab939b74229fa210bb999b5ed97778930bf79751aa101f852c5e94823d03e215e544bacac9fafbde3ef0b5f7466dba40bed213b0eba213be9ce94690c7e0f7748736b88fd6151a174ac3c7e53f2a6fe2eecd54813ca8065ab963c58a97c39d613b
def bsP_9 := bsP_9_0 ++ bsP_9_1 ++ bsP_9_2 ++ bsP_9_3
def bsE_9_0 := uBSE 28 0x2028e411023c7a8e6a800b394847e55df475ff3073e56d0ea7a7ddeea2643c7f8d23a3f3a4ffc6a6fcb6aee5a12b81c30c7b9833ffd54396e73539a441eb75c59931e61565cc653cbd1bf5abff409a81d613e6502ab4c13c6995322108f79a725a92d63a13bcbf2be47cf692bb0a4bfc4701f59e415a16446b5490ee4e038efa706bd44752673f5daf3aad02a27f0680acfd330b3fc1af6a00442515271b252cfda8ca96908675c65c946e87b8da63c090b1ee72b6decd1d9e0c3fe2df0aadfa4d15ae4eb541ac21d4f688b15faf260d72fda4fb401605a88b66fe97a5d41749bbef3a
def bsE_9_1 := uBSE 28 0xa372f68bf0c833c93d2d0c86d3f6d2ed51cba3b29a94d2099b65154def63973ce42e04c7abd1f60359ec2aec065f9852726a357e18777ae8ae3766bd6a3f00279fd8bb8a3a3df82395fdf7832cb0e53fc41d0e9ed9709f4455a556fda32d6cca3bd8cff4bbf7cbc55b7aa4893d92366c48e4cc9f05307e808b12489a5c01b0a946829d6bf026b80f6b2c55e2d13f33de997f617cb182f7fcb8f74f985a18be03a348ffc961c513ded5137ece9a617249135eb47cf8599222246002879323cae3e31574fa297ddc4d8ab52405297ab8f6ad30469d4b45b01178de2416e671f3fb1c0fb9
def bsE_9_2 := uBSE 28 0x2028e41092a1324e99a91f6729b2525cec29411a0a01f65e1482a122fb69c6367f04ee6fd9a04e5afd9c2318e43da24f2823d0540201481e8b0579c4dd43b8c466e8df13da0c7fc63542254863f28d0a74c7c345b3b6ee1809dbfa812be400b65c33555e291eadc3f2b19521c4c58b0b7fa5e15ddd3f861bf49bd841f25ee0a43f4fb25a4a22288d0d8b8fbf8d44cc1eaabf14674e7a7eb28388cdf7244eb6cf79c1080cedbf27e3f6af0caff3f1719e5c331f286d345a273dbd5c5c0efef0a38e32f6be195f0192d3d5d6cb3a992d581715c519ba7dcc112595046756b6005a762277
def bsE_9 := bsE_9_0 ++ bsE_9_1 ++ bsE_9_2
def bsRem_9 := bsH0 ++ bsP_9 ++ bsE_9
def bsP_11_0 := uBSP 29 0x3402b25587bde2cf9c6ae27b1b65e5240c01b3bfe6bbcb013e901e55890873f7a9aa37301a962055b830aae3c3e83f2e52c327a9ed0c4206ef06d20777a4b0e3af3333ca1a9b416a04fc24153cc856d4270d22ee8fe28569b22f63d89372ed331a3c38528d9f08837d981e5218c61a5f8e9e4532220a0a3fc0f99f96a86e7cc86f28173d5405fd302789687cb0d70d811f326873f3b72718976afedc50f42feb788df8795066492784a9e75c9cd3c6b7cc2eeb69296bc4d0ea944
def bsP_11_1 := uBSP 29 0x46b2a8b6f4dac012ba0409fd1677ad5abed23934fbc00d0bd119a36ae8384abec00d5370e8533e6b84d63e0e3052e33db0e3795068b52d0cbdd29242743dfaaa014cfa165e8ab9004eb4eef1d73b05475f808866cdd6acebfe388c89714c183cd8b762e4c26b6aebe5f2cfa8dcacc4436b1dd5b93849d45f2bdb5813ff354afddc97664c5843994dd5e33002e089047b1c2dfeffefe787bac0df14b0ab0fd19d6962c9c189be8c41e5b06b0065977b6509702c5c82472c38b99bf
def bsP_11_2 := uBSP 28 0x809d36335184d7f967702ca0865b10e8df8c063f334694a93390c704e75de5c237ff927f4466d7d85832a69e60edae18c80c408589005c2d12bf857cb26734244f71ba1bbb758fe383f9994cdbf0aedbd45451c25856a41e8d09cee0463554e1e983520c663e8f8bf3bc8a7832f4d804821d024c36e31bda929cfa7746f9059024dac3f91292e680878fdf0b0b7ab655a3859ff3e4b92e789cf1360830905f6f106d92cd29d7ef971b84fd71b7be21d09318a073
def bsP_11 := bsP_11_0 ++ bsP_11_1 ++ bsP_11_2
def bsE_11_0 := uBSE 19 0x9eff8e2676fb38778e088e6d283233802ff0a7a3295cd51bd2f247a02314b5e3e013783ef33e21c5c6e9daf4b7164ae46c954397236d2929ec552b0ebc10145cdb863c45998f94c6d3609eb488ebec7b3cf6a8f7666079b24cbfb8e0110f738c73574ccdba3d322a2cde47c5bd5988c6fd3a2f0b2159ad8a77d32a5de4b3da44b18e2cf207d2b5206b00d3cd730bf9a2888357196e305e7111bd
def bsE_11_1 := uBSE 19 0x26f9dfa78a95fe77b0f3d59b899fa2826ccae4ec83c1eaa9d246a8adfd6f984385d062872cd690689a3ffff0fa518ffde93b9c21895664c611bc58293be19ddfacc7ce2a021c795a5fb9285439903d6ada4e22776b4dc37cd72f03224a751adad1bb45b18b62a2a22d495d0332e49e33fd7c79e86810336c6a99b0716804336d0d338af5e8998acf6f9396d2bff535f49320bdb61b464db6f3f2
def bsE_11 := bsE_11_0 ++ bsE_11_1
def bsRem_11 := bsH0 ++ bsP_11 ++ bsE_11
def allBSTree := BTree.ofList (bsP_0 ++ bsP_2 ++ bsP_5 ++ bsP_7 ++ bsP_9 ++ bsP_11)
def r24At (s : ℕ) : ℕ := ([0,12,2,14,5,17,7,19,9,21,11,23]).getD s 0
def lowChainTree : BTree (List InfLink) :=
  BTree.ofList ((unpackChainsMR 600 144 0xe93fecc6ae6b508156af70ffdf76efd56565fb079ae7a132f86a8ce6ba10230e67959155f1bf280cc1240883719ffa8329a78f145927c4e0d96be5b647ec09692e023e5472a44819429c127fe9e817fb38801a55cde41e21f344473feb37f569ada654b1524f3300e4b4fb6c01797af608be11e5ee51af3ed0560ab3f3fed472eaf1f303ad5ba821127d79e990a3675eb1df239efb7ece04f4d7ea4adeae2a6978ba008f5f7e58535d9a40b5cf100cf0448fef05fd64388e56afe553feba299c75cddc8aea44a61c2dc514d4c7bc5a6e43afaa5c152b0aa91cdd8f69b013343e903fa7d48daf5a0966c7e2f981b5c81fe602e66620bf9e4ebc4c13751436f8b9056858b8934ee006299044cd71c9a21a4f5d5194cc89383be942254aad30aa4966155083a0a4d7910f88bf2b3b4dd777b80bd1e6dacd208dccf330dfc871532204362809c760c760cc7165b8257af0a810663cbbfd25dff13bf03499e8689ece5a88fada4b0e3b8349ba897cb4aa62a667abdf7f206c5a4d46e78b92af5f4b65f977b48471e225f125dd086821de68a4a39cbbc3be673c7f5d5cac50dc793a755fe845ae67c50e92db02b57a3a7b04f150e2d494aca196950d083a326034fd90eec8ca20e8380945ebff21361409ba46fbcf97f363fe6b2b346ce5c59f96a782369c300501e8f5af3ea08c14972d3d8021fa34d3ae38becbb158bc2c2d2ee860aa2db2c43f848370d6b86d396afc2f028dd114fa0319d222e02daa5439fb6e06e90b027a2a841f188d49aa86fbd18c728f10e01d3ec7194fa4cef5016dfd91d38f6ea4834bd7c2accbc6a935d7a874c4192dfbafb0dafad2abc018594320d160d4c0bf4dbfea170f6881b2c3c3d4d1789c4025e92cce3b5c16c11b80c3507541130345f20cdf7742b16e0b9292ece1ad0e8ccdb8d04ebf90a9088b03d331955d7e99ee688315f746f756669239697400d6a0d24f0a7a844ff357cde2d16a0bac5c7237af30f61109b01373).zipIdx.map fun (idxs, k) =>
    idxs.map (mkInfLink allBSTree (k / 72 + 1) (r24At ((k % 72) / 6)) 6 (k % 6)))
def upChainTree : BTree (List InfLink) :=
  BTree.ofList (
    ((unpackChainsMR 600 288 0x46ed37ce2d0cbe527716073d1a04f9246731bd9c5436bbcbcf3bb0706944b46905ebf93c23c8e87c5d7132710d6366f6dc09ef585c8b9791fe96428b8430107c41fbc204db8cc5afac91073ce485a7a54ef431f1d4a6045286461ef4c7f3100a034d2553ff9adfcb1b53ecaeef35e2e26da481af4067e5e50eaa8f57a8f3b11cf3ed8776ba9bf4e33569c8e20cb20c3261daec969aca0df82543cd02ca4a0669d5c636fdcd8d0a6be77eaa62e77b1e5951797b22064d175f6c69fabc36de3328a986595fd3a87d7e363bc686fe9f75b0ed28934428c71257b1e6974030c494fab7f1328c292a8f376162786af050dfb406442a256dc6a7a75206063cbcd152bd4c83acbbb991098a0a0a4bb9f05b687d148321a07b5a5f75095e1c15d5ecd5280f775a0574f0751406fabf00332975fb83f784a7a7e05b6c0914be0b40bea2af0868b393b8c491a7019e34f2ecac0ef0e9270d6b7329791bb131b26cb5df390d10f36eb4243973663e82cc778d9f0476db15ddb4fff043a8f34dbfb4346ef89f912fc7f03d2748b144173346353a9125a0f0c03bccdbb8177af1a754ee8b0b6a4952b90ff724d169164fc9c90583da9bd8f73046626f61317ecae50f534192146c123ce4786dd8ce1d50a3c2fab81f4ab8c4fc493b78c986e1a0d0514da15d404caa2199458ab3204e3271e07265f62a52187f63f56814ff4ee093b0847f840f904198e02d89c847fc1c50670e81e5de2f947cd4a9ad2da4c02053270ae8b39d357b0ee4643455b1cb8be976b59d66049cd011ea4cbb3861255126541f9a400ee13520096c51b197b5184b0fb2eea8281bea31f45a3a600ba1d753f9655a1551397cdd8a88218490525832b88b3973fd0703666ac8af95485315e6cf9172f462b706b7883af94efc7fc62a4b34af3249ee01fc698dccea0cf700620f0cf90bbcef752ac38dbd85090a5d366f2d372f2565c299ab7a7800c4bc8f8f7f715ea8f3fe9d38744e424eec16a7adccdbccfe6b25281ff17051108209c35416851c9ddf068c9c5b7c859225a6cfd388cd2429f8d930497571fab7e3588c36acbc67e5c204f0476dc9c751d820cb4bc58bbe8a6ac5bfdec481277abe86c57f4abdc475e44efc8bea0a8f74847ad2bb1e7125e30e1e0a0d2558e9c787764e0da1432729d7c9e5f5062223b88d3915fd7c0a21651d14afcbb7b51901a98f2803f7a60504082018746f85bc154c45709bb74).zipIdx.map fun (idxs, k) => idxs.map (mkInfLink allBSTree 1 (r24At (k / 24)) 24 (k % 24))) ++
    ((unpackChainsMR 600 288 0x470f31f67a13e03ecc7f7980b9ea81b5eed466f51f21d5e44bbf1866cba5165d4ab36265abf00e762be92344db639551e896fb3d75606a1dbb8fc8e6ebdb4b02b6447e37068e057c9a5b2172f3a628a8b7f008b9482bb0582de59a3b5224b22dd6a0617f1a9e3c0890cfa2dd7681250939339335b80f6375b59f9e2be0e4ebf1abea6d2bb4d80ce6fe46fed1b5d3457e90b09ba660c6d5d8c43d243c35fb503ea01e270976996974f43fb273b54f1d706407b987f69396e46f9b8841eb9d43196e3797a493dba3c744219ab5418becde70d29c4ec7e1e356dc11c49340f19755ba4b517a6791ce05ea56120ffbbdb21a2bc050246ff4a084dd147c86b06a5e933f2f26a1a1d40295f60df0db4dcbbe697d9ee815ab7f773fe8c430ddf488dd5dc9f1df2f55cc2d65e7e125dbf7f0a69735e09b7f3001591148f0c68f604663eb28daafe1ae506798e987a9a9fb995cf0ba00c3bf42e622e05ab1b26bab023622a7172395ffca6ce89bb72d6961b012a6a8fc1cd799bd0cb8b3014701640cde29377f9acccf4086835ad08c4d5dd170c4824c8dcae9d14c64027368de7bdbdb989b6b9c8c6c9fc66361dc17703d20fce44ddb17a40d13936460bf3c8ad4f74952734e711a95f100a26ecd4f8d52b6da34f64d7470347c7f7d71f74242185caca2169ddd174a1f8821d033c0f524604f5a760bead80fa30c205437820ff1d1e782fa15c881fe399f9dd49fb8232cf9dae02ec4d0a70368230a2aafde988458dc7b3f3a013bedec8db075cf14bb61536cd9de25d07055cdd1efc9d280f05661cfd83a3d5b3b704ef82229f052fccb825a1f6b00a8de8fa8adbefb8d99eb203edaaa3fdf7f6d3b5071f31a1d86f5bbb5f32cb9948ebb6d54c3212bdf9f14fb0bd207609cf39b4037b258716bd0c293c794829cce493001c8209b34a3f771579d9690db5956748e5cb4cc741bbb765942f3285c7a5242ae7df2f8bd4ff952c72015e64cdb2c7292ff53aa3cc685e9469d1c592db471317f00db7be50b7d2f0a4070dfb8a155012e0b1fc8f3cfda2c8244f7ed6d3ee7ed8dc5a210f736725e3812e3c40992ed4e262da8a4a3ef38919b5e3e0e409cd9b1c321289c8683179085c46d6a0003bdd5ecdcbd6ea7fe74c5aa7725d417f3a914cd43163b3fb1eb8ba6dc74204a525304ab53235165cbc5b22aed35146996e360e9811cecaf7cb2f8a2ca1196d8fb906c63b5a06cf01cab5a6).zipIdx.map fun (idxs, k) => idxs.map (mkInfLink allBSTree 2 (r24At (k / 24)) 24 (k % 24))))
abbrev lowChainsB : Bool := (List.range 2).all fun ci => (List.range 12).all fun s => (List.range 6).all fun t3m6 =>
  match lowChainTree.get? (ci * 72 + s * 6 + t3m6) with | none => false | some lks => checkLowChain allBSTree (ci + 1) (r24At s) t3m6 lks
abbrev upChainsC1B : Bool := (List.range 12).all fun s => (List.range 24).all fun um24 =>
  match upChainTree.get? (s * 24 + um24) with | none => false | some lks => checkUpChain allBSTree 1 (r24At s) um24 lks
abbrev upChainsC2B : Bool := (List.range 12).all fun s => (List.range 24).all fun um24 =>
  match upChainTree.get? (288 + s * 24 + um24) with | none => false | some lks => checkUpChain allBSTree 2 (r24At s) um24 lks
def finTU_0_0 := [mkFTU 1 24 12 0x15e9a16958fafde654fec4cb5866106c2d014805bd3adef00da5479ec9c5c740540e3cf895e04d10cb90c73285022b22222bb4a08e19b184da47334a30cb29461d18c157840667b89a635ea175c0e56fd88c18]
def finTU_0_1 := [mkFTU 1 32 12 0x150021e8392dd1dcc42220a9d2304a62838bb9056680340e67691b86f55ac812098d400e386e34b345f5b672760a7ae8f9d9ca121269679163737cd8442a18a6d59b337c8c63615e2b4e5b2245b53b42d549ac378f1f7e5d85a08e8102f4c28e0c5adf4f7418f324]
def finTU_0_2 := [mkFTU 1 38 12 0xc81b1ac5e0b6d97e6b4162e2e07c7eb8d46031fa07dd206b52892a361747ce49d64144bf1a07ac764a37630cb5ab44ff9fb447ae7938dca98235a67e73404ddd8dea2e6642712c772c7a049c5aca84dbf0e9730069509f16bb7de18dd409e3e678caf5fd96d4e2e80fb83762d6f912c0ac38a88d11cefbaa]
def finTU_0_3 := [mkFTU 1 44 12 0x3215cdd1ed2ba7352e36abb6aa8e2a1aa413813016a79620b138e362e6c57d95b6f1d2b39ded0600e7c79b6262cc93b33c20259be3e0cce868e05b573fbfdb9d51f9f1eacfdbf66d36b5578b90bcb2cea33096a442a703cc8fe63d2b05a04034682ca5e66ad8a3537f066b8569b8f56649f7ad724aff603990d9258b55d095e8014a2dd5357f55dbe8]
def finTU_0_4 := [mkFTU 1 50 12 0x43bc31ba8f2f646bfa5f03cc4122a9531d32e042530ebb323f96ff1f11609303a76211369846d0b362233ff0dfe7841944329b04cadbd38276d709c8ad84706f013cc77d8f5bd2f4fa52cb8ebd0df47c4ca47399aef150b9714ac54849b2d236f76fe797c5d71c37ffdfa894f0778e1f52ad04e25c27e9cd19077b1e61c1a015211f60698875a8b6113ee6fc7c4cad7a4d892bbc7875e2214dbe]
def finTU_0_5 := [mkFTU 2 23 12 0x81d5eedd9f783b69e0de16c691c52ee6eade98d02735b2de4ab5180a7c486725dacf122792f81f30efb5866347d78d98615d2a4cecdc114bcead429ee4aec111cab38afea18c828de0722573cab16c6a56b06b0]
def finTU_0_6 := [mkFTU 2 2 12 0x1260dc55da13fb3de3a2a14b8462f738607945bbd7a9236ef5347352a684640fc8]
def finTU_0_7 := [mkFTU 2 30 12 0x7399326363e77d46074b2a2f071e1a9ddf925ebc70de547c30502f55235a73acc2eef0207037b7ff43980258202cc63715071fa9591ed749941bd4c5d25ba280690c3e9a476e7610e5401f089433c4dd2a9cefb6c6a2c1ae0981ccda31c4f3b0fcb5f88290e9]
def finTUM_0 := finTU_0_0 ++ finTU_0_1 ++ finTU_0_2 ++ finTU_0_3 ++ finTU_0_4 ++ finTU_0_5 ++ finTU_0_6 ++ finTU_0_7
def sps0D_0_0 := u0DChunkGo 12 1 0x5325d6814831037107729db9154e32f3a6d7c1f7ecb28939020cafef9aa32c753384cd566aa31e66c42c13fcb6870f5d64e6c980575ff2620d9159b0eaf90d16ba11da3e7c26539d2ea0b7868c1a9b16c7fc811ca5cb2914551b299
def sps0D_0_1 := u0DChunkGo 24 1 0x4e767452fb8e0c585704d4c0b7f151ff321a85ecb44d052cfa2f5e4bb3f9bb37b14a6b0b98a0ea92fc0ed645c8d9148c5bea6fff5a631f96a88ce23a6db7a2df67c01a99b5beb75df750aad652961c38c005c90cb
def sps0D_0_2 := u0DChunkGo 36 1 0x40de95319f82a0c2fd1b1f6463bd4ee4680807cbb1d1367639e037f3cc5f66a5400daa3f2cccabd97cc505239a1ef210e3b6665fe7637b095c476af942f9
def sps0D_0_3 := u0DChunkGo 48 4 0x7be29264990eda42a06a6c69ecaded1bc5d38c163c06be9114f8ddcbae04bf9c87aea07763484d7ceba78dc1cd822cbc79d87640fd138acc8880640283855c2937aebcc989852a6667784ec7dd587
def sps0D_0_4 := u0DChunkGo 96 8 0x3f7f689ccbadfb4482609402eabe031d862b36f569389045ae28e58165e84f736abd2d70d8d94e025dda74c955468c2763a64ffe1dfbe2fd61ddf1d2639f53fa401187452ad
def sps0DM_0 := sps0D_0_0 ++ sps0D_0_1 ++ sps0D_0_2 ++ sps0D_0_3 ++ sps0D_0_4
def finTU_2_0 := [mkFTU 1 10 2 0x4399ded5634dcc399345c026c802e5d1936ba,mkFTU 1 11 2 0xd5f27e5a3ef29583343c38195e036b154620cdb6b,mkFTU 1 12 2 0x995e5f2786e53fc4b77497ca2f2d691602983cbfe174b,mkFTU 1 13 2 0x1fc66b96a25bbf64b932ee7fc3a3e0ab3cb5ec3c2fba8c0847]
def finTU_2_1 := [mkFTU 1 14 2 0x27bbb2aff469e77f8f895e9d3919d79d3254b0efd274bf7ba772f9,mkFTU 1 15 2 0x7a010e8c1a839a569a08fc238b948873722b091e74737d2d55cd66e535,mkFTU 1 16 2 0xce963a91e3f8a732c4376979236264a045e754fd33ff1dafa416329ab996bb,mkFTU 1 17 2 0x36ab2a7cee73fa12f2349590936fca9cc9f52f7e50262072402245d5cbbfae03412]
def finTU_2_2 := [mkFTU 1 18 2 0x29f16b5b8e50815836fccd42ad4c0b9e39500d3dd7f2dadb1cb5a6bb1748ddb73506368,mkFTU 1 19 2 0x1b47f324564efd2c2ba3844c1af5c81fb544f9caba65e081ed084b811d2436c30338fc1d4e0e,mkFTU 1 20 2 0x100f5d286a0a2480ec1cb0969c5c340b17a488721da672b44773ea91abd34686790aaed850d852bb2,mkFTU 1 21 2 0x4f3b50d5d08983de5d0b91bbe53e009e6d54c54ddc6ea60b55713a05afbb011760be807f5536b00e6bc4f]
def finTU_2_3 := [mkFTU 1 22 2 0x1ab48466c419832cfd87e2bd7e606f93e828d3071ffc80c530a257322d835b8396eeac1799d4a00cc438c69976,mkFTU 1 24 2 0x49c698c25ac01822af96b8168fac0a2030ce886e17f4e46733309c79aa14cb80289e551597f5672756d07045042a9e9be0d,mkFTU 1 25 2 0x2bf19098fac29876a823be024cdbe054286acea09b8b80c43574b8ef9ea77f414b74aeafe2468e6da5923a3f0d1f83326174d884,mkFTU 1 26 2 0x8671a81ff32c10f8c114d11c0819259884a18e353f6ad566471d05cc63df95a39803f7b99c5f573377d9b9ec2fc424da49e811baa31c]
def finTU_2_4 := [mkFTU 1 28 2 0xc94c756ffc8d479b72ec3285c3b16b984d64ce36c49a5226fabba667ef353333480032014b6995846302e50c41df88348abf37dff9cf9d85b79f5c,mkFTU 1 29 2 0xb945eee2991d475da15e0d441cc2e1c728fecb13b945fc2c24a82aa08381344cd9bdfaae0d77bfc81eff347959d6b424b4dc7d40d3ef1f07a155e9d7a73,mkFTU 1 2 2 0x14327af165]
def finTU_2_5 := [mkFTU 1 30 2 0xa0622e89b242c909348bca1b31605802ed102dfc45945d90e92e841c8ef1b5034bd3bd5f209399dc0de95d5caffec6017467e6fb0b8036a0225013d1eec4d7e5,mkFTU 1 32 2 0x6371945fc41cff512f408ebd0f6e6f8669f661f2b67f14830cb5fcaa28de11c72574663ee76c60cc91a86ee7d3f5bc017f9ad2fe09c1405e80a468760a95536c1dc87635ef]
def finTU_2_6 := [mkFTU 1 34 2 0x6c0aae2a9848c6d3871ae612b740f7edd3dbe555df4930beb45d79dd24b9b8782e7da2e37c3f73cd6dd3625f0ca83eb1e01f5162a94ce12782bffa7ceb750b88fcfd5a678708f640efd0,mkFTU 1 36 2 0x6c56379ead4ae2c6c631232fcd56a3b01392b57b7932cbd1d4c2b62101b4e1e31abd316c6084338646ca123b30c8b00b2cae643d7a21f85489ea7fe9050ded297fdf007a745c9a731141547a05d841]
def finTU_2_7 := [mkFTU 1 37 2 0xb37fc21efbd9205810d62463777f73c8dab09b2f8de4142fd7a012d8e4149eb7d5825abdd6232a3916447f07df0bdfc8aef86cc1f32f4048199ab3c9cbc4cb3023e45a9d91898d0938617bc37a3d2199863,mkFTU 1 3 2 0x11ac3429a614e]
def finTU_2_8 := [mkFTU 1 42 2 0x1a736b4a20bbc5c8855f356b487d201de2a19d160c8aeae53b91f3c3bec632525888ecb14c02a328e336ca4b7acd74f67d91320128ef72d8126b4c88df5ea21c23ad514d2e513d7ea04a6758d07ae45355990ed89304ae90debaa051cbbdb]
def finTU_2_9 := [mkFTU 1 48 2 0x3cdc2abe38abbdf0739d3276ec0a480f5f20f530194d565c2571fa49df89f7c4b7687def5919b249bfc458ccec4ed8db187fd87d71b2e5891a3db7742a6e7559f5d6975079c242c10bd0a6d9403c026966fe26e8013ce9c96e2d42a1749114aab362e447fa0dda26e4adcd75237d8e]
def finTU_2_10 := [mkFTU 1 4 2 0x144c89827ec88be8]
def finTU_2_11 := [mkFTU 1 54 2 0x60c59c00fade68e48e9492578ea22bb50932562e43e34c9db8f6319e1a78a1999656df00bbd281e0dee65eccaccd88564bd994ffcd23a89771b4561971eea97f1ff96ac13de84deab33a5a8e7d80a0275284a40d6f4b9c8d5d102d1c9d0a42500f9f0dee15eaf94a73c016bea5026f48b133a21bf1e400e3ea0712569f36aa7]
def finTU_2_12 := [mkFTU 1 5 2 0x3753549c4d012a1f292]
def finTU_2_13 := [mkFTU 1 60 2 0xc283f760183ec6bbd03839a9d22d82175ef74e4692ecbd3b09dfac25437387969cf31adfb82304aebd831aa07086be5d9823ff3add6a3646ad4d3444e8ef544bfe46ba09f488e9ff0945dcfa8115128306c29ce91c9c6a589f4d36fddfbd78319d0f6807edc9ac1f7dd369ef7692fda03244ba405fd36144a984059f498bc49b925ed04d291d454aea3c8c37ea4670c2]
def finTU_2_14 := [mkFTU 1 6 2 0x123539238609386be2d3ff0,mkFTU 1 7 2 0x521583f68c1c196977c2c63f82,mkFTU 1 8 2 0xa02a91b6e44862a2ac2e2b41af897,mkFTU 1 9 2 0x13066122f55922410f45ffd82510fc223b]
def finTU_2_15 := [mkFTU 2 10 2 0x251a8925d5632aba2a946f9a99287496ba344466f7d,mkFTU 2 11 2 0xe62f027753298a53752179fd06ac6121df56842a2c19e1,mkFTU 2 12 2 0x4a0a1f32a45cdec2bc9845e0149a752e96db40b45744e2575a2,mkFTU 2 13 2 0xd10b59319455e72689e659d2557dea61d51e78dcbf583802e0c6bdf]
def finTU_2_16 := [mkFTU 2 14 2 0x1dcfbd862b00898791c717ec438ebb70e9b2cbc2e488c448db0869f53085,mkFTU 2 15 2 0x46137f8e5730d9b725c55dd668c6ccd11f2eb7f060e269fa22badb347138583c,mkFTU 2 16 2 0xb2bb9ee917fac40f59cd47937ec1b6eb8102112bc32f264ad83c15919196c47b103a,mkFTU 2 17 2 0x121ae632b8d01398ee5ee7c231500a6f6b3ef1e359d18439d8f51b6744e8297f7a5f0f9a3]
def finTU_2_17 := [mkFTU 2 18 2 0x4afa17bb39f2b561daee5879167cec08b37b4024869710e1e4686bc363945276b8a5e4710a66b,mkFTU 2 19 2 0x32a3289a210cb892339d80d62eff474d411a79e61017f503b369d82e9d4cb78fa09a71c7883cdca60c,mkFTU 2 20 2 0x1659b84f989aeb7259d506caf2d3c004aa1fd13e6d6707b164f5bb6a4213a15b1d7e3453a126b00238da672,mkFTU 2 21 2 0x1342ca67c90f38a5464b9543d195633c58b638e0fe87170d7f45151167bd910eb50116fb1fa21c562f3cc4efe53]
def finTU_2_18 := [mkFTU 2 22 2 0x329ddad0cbfebe2a94e8649248fac59c8d8d008bbb49340a2513d046068dd4e8b1e3b53381b02a751eaae20276496709,mkFTU 2 24 2 0x51c94302fa1fe1690d443bd2191f49f88b67bdad2d8acf83ef91660bd4dca63121c8240ef997b3e71253450dc56ab259367aab1ae]
def finTU_2_19 := [mkFTU 2 27 2 0x5d9d68b260581b25742c73b9b4dfe3f788954eb9e1ea5d10238ddb29e86ca9b87ba304095d3e357c63957804e5b9caf4bb075f5ca472d55373bf7427,mkFTU 2 28 2 0x49d21925b2aea20d8d064d74532eea972efce580e2e99f5875f51f479e56b3a739ab16d4a8d91c13030222a9a041d041e93c979536790ce241bbc6f0f5570,mkFTU 2 2 2 0x13514c161fbf2a]
def finTU_2_20 := [mkFTU 2 33 2 0x13aea7ab6d0fba91787d1f4834b9a78e9c53c9a0267d2297f6b958f5a7bf32d00c1fc8dd9b4fa496184e0a120a0c424555bb2e350f7f1804657b8ca1302ba9b8610c32a34518b262bc1fac,mkFTU 2 34 2 0x6e12cb71086aa3861759da004e85a02f60f6f52a782fb488d44c0ec8a79039970caf219bc07fd764c002d3c2ed927f21a5b2894c26a387488a34700c4f6da6d2542745f44484c7d0858933bad56,mkFTU 2 3 2 0x27d5eb0a30afb5a12]
def finTU_2_21 := [mkFTU 2 40 2 0x8e9bd977dbd540892cd168d6b52ef80a7c4c203916fa525cb2c2c216d31ad1c80f87f06e0b9f7e57c0b1795ef77ae9ae2a823dc8817f00cd0697537d9ee9e8b8500e915abee8decc2a69bc14eceb8266f165f6daeedeb549fea719f844]
def finTU_2_22 := [mkFTU 2 4 2 0x198fcf9c9f1d1091d616,mkFTU 2 5 2 0x1e7d82778319cd6c46d10532,mkFTU 2 6 2 0x1ed53d4ae0d493793d9c359334f,mkFTU 2 7 2 0x6cf1e4d6a2f4c1dc79cadc44b64ec4]
def finTU_2_23 := [mkFTU 2 8 2 0x437e642a40bc6a4f91d17347f63ec01d0ce,mkFTU 2 9 2 0x1f5413e3579df789735cf82cdd07aeff4e1b4ce]
def finTU_2_24 := [mkFTU 1 16 14 0x9f45bf5d0fe0badbc2653478ba0538dfd36522d872fe5152a44f05cebdea7cde54558ae85c2ff40d9c867781d82f19a4c2ae0f6eaf95083f37eb694efb3ce35fd5daa15887,mkFTU 1 18 14 0xbeffa28e90c3f42a2f6be152ebfb728346e1fcc62a0d1f73360edea47ffdd5a08083057b33fa152f3096826e739d7370cd86f4c7d71727cdf61b58c8b8a88d74c44a1cb31c70d0e678e3]
def finTU_2_25 := [mkFTU 1 24 14 0xde7af0afb0dc46e149b679f152e7d845f6067b97ca9d1122f78022092b696d92a8d654208a77749f718392fae201ff688dba739024d2bd7fef81801e9c64c31f347a770738e48b40caae5ed94157789204d83152f436d0889eb]
def finTU_2_26 := [mkFTU 1 36 14 0x7c20037b664b41a4f8627a28717344e850f7ca6d251523f0468c7b5906c462f54d4cd44280fea3c1d6a6d76ea2b6dcf7bfb7fccb3dc13195d7425fa12088b87dc7537852052d62434397cffce3c3d2250c247bea5e82b04c56f579933691219ab9082e0a00c7bc870442c979d83a85d4e72db99ccd4e3f7310a]
def finTU_2_27 := [mkFTU 1 42 14 0x7627a8efaa2c17d2c4d7250bacf1c49df58dbe518fd5606d0cade5e5c0164aab65fb53352da8633e08b58c2c34c49c50e840fe62925981ca53672f9b3cfb92eb98113dee03c00cd33b4143295e1a0a8bae96f06cd5f952085bb0c7406002ddd7a868dac1ad8259ebd673446bd7474d45a1afb15a5007c9227798e568ab4dd6d6d517730b3b5a680e290e0]
def finTU_2_28 := [mkFTU 1 48 14 0x26749229d39c6dc6f39d7eb045033f7435bcb9eb9fff2ea4f84b25386ee0c9669661ddfef06ced7da06de33583d3065265dfb9a2168c5d316a06dd12ed2856806c788c9fd341ac66f74139d38178b192699ca0f6b34f46359c17d55e5a54b01789bbc97c8273b63f8a41757197ddfa40b59c08056208e753ecb677a81c23b6fd9ab81524d890f2f37c00bf4375f98f47436fcbc8c7bbe100a7371f34]
def finTU_2_29 := [mkFTU 1 60 26 0x3c796e1c38429b583024b4121fd4049be55b198d935049321759513954d882d7c229ef5de865fa2d93a3d1e930fc54f1346704f3fa9edc58083483f8182d99808298cdc0b1140e0cfe065f216b41797a92b9e633149537e528cc5cae93e104b035d095407e884b25a5079e65eaa4095bc6ecdae17c4e3e57a5957c29042953ef565cf37b202a2dd2b7a82f5e1bece6a251230bc96edada4dd5d2c9bbd6d638c3bf2ffc707c7e4cef3eea4011cc0a7fdfb010a34af18d40b2d666de63f7785e1519ed947adcd31be2781ab1a254208a17e2b227fb9d54c492530c6a39ca81ae411e0325d6b6451ec60888b81e2367b0]
def finTUM_2 := finTU_2_0 ++ finTU_2_1 ++ finTU_2_2 ++ finTU_2_3 ++ finTU_2_4 ++ finTU_2_5 ++ finTU_2_6 ++ finTU_2_7 ++ finTU_2_8 ++ finTU_2_9 ++ finTU_2_10 ++ finTU_2_11 ++ finTU_2_12 ++ finTU_2_13 ++ finTU_2_14 ++ finTU_2_15 ++ finTU_2_16 ++ finTU_2_17 ++ finTU_2_18 ++ finTU_2_19 ++ finTU_2_20 ++ finTU_2_21 ++ finTU_2_22 ++ finTU_2_23 ++ finTU_2_24 ++ finTU_2_25 ++ finTU_2_26 ++ finTU_2_27 ++ finTU_2_28 ++ finTU_2_29
def sps0D_2_0 := u0DChunkGo 14 1 0x18ed2f24d47977a16ea87f5b8f3022cd31541bde676bfb98f1b6bf1476ad79536b958838e096616faf569b1f70481aeeace0e4999105d3925ed712e32d80f9aab3d6df62174f8417e57152a70e9fc2e979ff97abed7708cbafaed28e7ab0c20f454a9a225f85a7fe2ee3f
def sps0D_2_1 := u0DChunkGo 26 1 0xaf34d53beb5402ef8f4a6ce73e8ae75210225e37a8571c32fee611ad928150f21f955744627357e6d4ea6becc1a517d9c2f168ef1a323e1ef74c53b498808356e812449c741eb35a16678b2abb3a7b84c9b7c00dc3291abd74deb3455071d70e232cf826645161fb
def sps0D_2_2 := u0DChunkGo 38 1 0x566ac27b9d6c21fe437c638b75d3996c39f2c2e3caa7743d1f3eb00fc4519ee56195f9b07071b9ea5d9036591684653feb6ab32843a0c171caa52d77e5f1bba4fe01e9c93e85a0ff90bcc6f6df83221b4d55aa6fc2baced356df50a0f
def sps0D_2_3 := u0DChunkGo 50 1 0x11f55ab06723525d5c7ca6519978ea50e06941cb2e6561213ec0d959b1e2f25497923a92248593b8b4f03874203efdb471774305ad665a2ea0f6d5bf7beb1132175560698e939d3a7b6c1a5cff4e925bb74610a98ef99376666a6a29e683d
def sps0D_2_4 := u0DChunkGo 62 1 0x3bd7b78b7f0f904453638663e61b5a7a18b00168ee8c84b75f94987553df391963af29d83c584811af5f3866c5a5a47f5b5cabffd8ee4bd2affe9605e6b07ddff669a54f2aaa3178824836beb44cb008006ef
def sps0D_2_5 := u0DChunkGo 74 1 0x4976edc619e08d2ec85d04447ecddcc528d67d4e45352072d3f1e0cbe593422b6da6395a141820c84d996d481732af01a5561785261ec86db41f12014402f2ac268e0fb2ae03cd
def sps0D_2_6 := u0DChunkGo 86 1 0x1ab8bac72dfccd0a437cf627736402a943a07be89f5ff8da1460c0318e4a611542be70a2848ab508a65d2ab286ad3a19677f4b792fac892728b6c5ee6cf8ab59372d69823ea862f250f262b1bd86466536643307f1
def sps0D_2_7 := u0DChunkGo 98 1 0x3fa86389b541016bcc433eed3153b4b7c88eebf086058f411c6bbbfd2c03cc0db956cf013d8c871ec838cca3d7394e08a4bf5
def sps0D_2_8 := u0DChunkGo 110 2 0xbbd40d4cfa60a436cc370f5b5046ea2389c21a032df2d3eaa6b184c727f7b176685af91c123598999a2b202612824350b37bc05a4cdade98766bccce8a76c5528ff4e3eda767f4fd1f381d44a37a495
def sps0D_2_9 := u0DChunkGo 134 2 0x61daf293260ef636802243a90f5d5712f6e9f4130b9c61a7acf7e1a9dbb4944977181a8f42f2a96fabbfc34eb01a8d4e947eee7cb102a9422c2e8e5809282eaf
def sps0D_2_10 := u0DChunkGo 158 3 0x847f1216d60398f3e37e9bc32eaf24be3cd7c3fe66a59af1c9a15379d8c20a9a56aa37cd5f1294b42578252b6bd64a94e9e10a61343a0dd2d433e22b22d35b8bc64ad1a0fb7ea7efff44f
def sps0D_2_11 := u0DChunkGo 194 6 0x747ad907124d5f8c2e4a092be2cfda774151c3194a2a3587f13d50f812b1104134594ca1b071aabe2312de2160068f8958b78657d0e088e806b62b873f3e8f8932f141b252486978ee82fbf48fdd8e796fbc47f
def sps0D_2_12 := u0DChunkGo 266 11 0x5853a9902a870b59b835f182fd631497d9d35be47121f9bc30d15e83c6f135cf7d1459d6181757f0248c541fdb9c94c7cb75d5f18decc7a17
def sps0DM_2 := sps0D_2_0 ++ sps0D_2_1 ++ sps0D_2_2 ++ sps0D_2_3 ++ sps0D_2_4 ++ sps0D_2_5 ++ sps0D_2_6 ++ sps0D_2_7 ++ sps0D_2_8 ++ sps0D_2_9 ++ sps0D_2_10 ++ sps0D_2_11 ++ sps0D_2_12
def finTU_5_0 := [mkFTU 1 0 5 0x20d39cb2b9373165,mkFTU 1 10 5 0x24d6910339583d5dfee4073cca44c6b0ba95e119fab417a2ad1f48,mkFTU 1 11 5 0x217cca56f979c031fcd490e41369fdd3789bd7561c1b2df003e32c745f,mkFTU 1 12 5 0x10c99108472af5aea9f2c08d150925d74b01a7079f0454f25223e5e77dcb8d1]
def finTU_5_1 := [mkFTU 1 14 5 0xe6c892b6fe0e2dbf1f91414dbf56917ba3d1c4e8724caa619fc9c5c188fddb43e3cc9cb,mkFTU 1 15 5 0x2b4fafaee1854666141f96289caf5d6e9a896b6368ba57b657ae9a1440d185cecf03fdfcbe43,mkFTU 1 16 5 0xfa3d3f9d0d2db5dff8ecf6e32d9300d9b3cfb11c34abf3cd8cedc0073b855ed70075dfcd060eed3b,mkFTU 1 17 5 0x2be1fddebea67f32b9c92cb58c3c2feebf41f85d96eb12008f7f8002f4000b87947386c57c0e3fd82fec]
def finTU_5_2 := [mkFTU 1 18 5 0xb2ddd3273cccb81e5b8450fe0eda82c360831cf2409417ed01ebab12aa47dcbb536ee4acc178a38368bbeb471,mkFTU 1 19 5 0xeb88284c5ef4639d837bc1b68a97bbb4dd3a75c37d01e37efc45f520b26134bd7eb442e47a8c841ef188829f5fd670,mkFTU 1 1 5 0x501074319dd2b92d96d,mkFTU 1 21 5 0x22bb0c43041400dd14ebe2375637eb9145e43441d5465a88b32826c2fcb931965fa7a19db30e7b71fb622caca9b6a6e1e9b24121]
def finTU_5_3 := [mkFTU 1 22 5 0x17dbe1bdb4fb0b0fb3180c4046a35fd5a6ef03f4d88c8fdf9bed876c0b984c883292f5d44c885279877ca59b834d193b997fedf5d128e,mkFTU 1 23 5 0x18fbd374d60002f19d6ee7edcc74fb340a349f5605a8277880ce78e7a769ac4077ec1cdecfa98ab7d0436c6a94d8717a3d888f61c453a96ac]
def finTU_5_4 := [mkFTU 1 25 5 0xbd625a9be1d19646a56ca22866669a89f7eda9f90b9b623b8019acac46fc931d97dcda6ed7821d2a4410f2684d3b9a6bc7f0d4164a2bdb2c60e1cbc0518,mkFTU 1 26 5 0x6dd28e4faf478ccd1fe7f920dd965466a326a7e73e47969b92ff93ecc5675359a1f8bf406da8b9c82384bda897f623eba51d4dc8bae8621e2c2127f488c5a89f]
def finTU_5_5 := [mkFTU 1 27 5 0x2e28ee15a9cfa3a5adc73f8d52f42438e7b1b8df3bb34c27ceb3ab186bbfd437712d3ba2bc5fef9be719871f080a8f38e79d86c443368c4b71e8bc4d1ed429bd2c331,mkFTU 1 29 5 0x1e41a595a46bf7ce4bb534a7f26a13b6324c26fe64ba98decd5b0ab85bc899681b0b766a69b62a3f28a5c5d746bcc726a75903a168f1b9b2da531f71cbb29aeb0138a3b2e9988be]
def finTU_5_6 := [mkFTU 1 31 5 0x140262373ada595d1c955d3ea08635652082d19c363ab401dd853ba97529e38b9c7328d301fc0602d842b37835d6aa3e2e21c5be0680cefbce5b2caf2f89924c71cc5bf0e71e544e1e82db5d98,mkFTU 1 33 5 0x2a441048910f9b292d10b69b2cd94c72517183d8a0e63914eb22470d77ef83ca23d8ec595ac857dfc31c3e86e5a94ec35779ffaaf2a7d470a82683f2efcc8bbdca229e82581f940a2c7379b9da7a1ed17f1f]
def finTU_5_7 := [mkFTU 1 34 5 0x4f3bdf8bf8b00173a47d90372905231d63b29287963774709ec9427f091c50d4ce5a9bcef987c624e5b97dfea5ab09313227fd8e9eb47fc4a9b85daef47627ffd7b3061529dc718bc1729b98999e49edfd81315ca]
def finTU_5_8 := [mkFTU 1 39 5 0x29619672e5e3e78a056837e86a5b0f2171d1a62a36105173c33df35205e72c0e65984e49caaedb6f0f5e8d7653f3c0e3533ea45c61c389e539ef41cb7cbd98258b2f98ec3546b269a751ccdd94edcc4e5dd9b249cebcc8c9d4130e7261c3fe0a26b]
def finTU_5_9 := [mkFTU 1 3 5 0x297947264ad82b23d510049e19]
def finTU_5_10 := [mkFTU 1 45 5 0x11a72643dce042142aa4621c54a12bcaced24d9fdc8cc00f939a2224f5665c72e88f404e82cd09c1c17f943aed0880b87acddac4d540bbced48fb16611e5863b3b0cd298ad97e7e58200d9b08227b4e4bc04655e04713aaeb103b36fb6a6bc5ece061f62c3c4ffacbac5a6c541faf3b290fc]
def finTU_5_11 := [mkFTU 1 51 5 0x19d506a299426ad29fd3fc4336426513504f21cc2c1eed3c31c7a03c4819fe51eb4c82395e170725bec971e77c7a7bdb4c81035a7a58eeb5ff6e00382235e178459448f35fb53a86abe0e4002aafb6b119c97e8b288a9629c5461ec945dba1f2ae78568119a11fbc296ee7f03206f63493e420b89eeaeff9d3062c3b73e408bf65f0b]
def finTU_5_12 := [mkFTU 1 57 5 0x13bccad2c5b5eebaccab8ca8b432019b678b2cd2f358cc651db7a62776ecd5992c09fc9a850e5f05d5d8a6f1f412b283e25bbf5252dd7c20a429cb222f051c36a1449f44b1a069842f816f3fdff5cb9a2998af1ab23779ec4ae9babd4cfeb857c296939d3f5be14a156a3a3b37ff51d09955331c8db35819c02a651af163479ab461dfcf9e4a1a5cab0ebf9e0157153f26f2a5c]
def finTU_5_13 := [mkFTU 1 8 5 0xece1b6b48b4bbfcfee5a79361a51f8a5b97bb0fa30ca,mkFTU 1 9 5 0x2808c9e43600aac2120a5117f20bdbb7ff6de92c56a98bc6e5,mkFTU 2 10 5 0x4df667f09c448a569e8ad82bacd56ec5213824e4c439f77ee14cf79474c,mkFTU 2 11 5 0x48d87aa2f63f0ad834e68cfc6270cbf926409543003f7682b90f3c7959fa8e99]
def finTU_5_14 := [mkFTU 2 12 5 0xd369772b72daaccfaf81010168d0f9b87391d9316b0729f4d0cb7b26ce02c0acba95,mkFTU 2 13 5 0x3113e4bf9552a5993b3bb12084008bfe67951da8218c36a2624981c836b5c8454132a0d09,mkFTU 2 14 5 0xdef004f9384790c15a40b5cf93b5915796475e284d814c02895e4c87a4a3e9cc4b1a4cc9e4936,mkFTU 2 15 5 0x1e2dcc4cb960f1fdd7a1df22571edf6c4a0e98eb66b21546f30fc33cc4183632d0892d4be7bda0c340]
def finTU_5_15 := [mkFTU 2 16 5 0x199ea844a1b93683b224934033506323197685e27f622ea258279b1cafea33c1509bcf27b6a7e9d934961c0,mkFTU 2 17 5 0x9c7ed4aa5efb558345dd277411eed98a1760b7ce22ac10bf56678f3f00fb02ec2713ec8f2cf18758115ff70d343,mkFTU 2 18 5 0x5b1b025301d3f0c6a88083a842cdee8a7f0b8be608d03be4fdf1e75ebcc26eb86d2e2b603690d1a566db64f4421b197,mkFTU 2 19 5 0x2f276daab0452523229b6c14fc4606c88476b706a1db9152870c929f1a65f344b4721443a75c73b60ef8807efa55f6dd1830]
def finTU_5_16 := [mkFTU 2 1 5 0x221bf109c48ec5545fcf79c9,mkFTU 2 21 5 0x9dc6a4403c64aecfdb5d66e1e53df85eaf56bb944fd6017c2f1493d5fd72ff05acbc0e81c1725ebaadb37b4017818464145c4f1420809c]
def finTU_5_17 := [mkFTU 2 24 5 0x1a2cb1a73e56532381f807de73ad2a900d3441f9148d9966fffdeaa88579cbed2c93513d249cef60945f6d59662286e354aefb0a944e904b971570ba0207d,mkFTU 2 25 5 0xa3a6f4a3f4e345e0cd9e69b0710c952a0a5f57e3fd4e71776c3c259b569abfc42808f63ca6f4669db548a3370873b35ecb75da1fe80ccdd19f34672f5f33664b7,mkFTU 2 2 5 0xbebcc2fc490f5b0d26640546ac5]
def finTU_5_18 := [mkFTU 2 30 5 0x41ccd2e25bd7e4c7b30c3ee8881d865a9e54cf6c87808287b0495f07e681e27c20c14fec0d412647620d7e62204c8f06d087d97a91ca0656903074b99febb80c7247496f193d9ff98ef4f4ebf63,mkFTU 2 31 5 0x8a8381a8dc10a8231410e5d59d77446640350e821531e72cd522e00c9014604ad88111b8896de99df87232ec9517a0ba3982cab5be3455a0ea8a4f6cb593e69d8f2f7f1fe2a8c5b99a2909d81d8bb542]
def finTU_5_19 := [mkFTU 2 37 5 0x12e157990e60a074d83ad8a2931e9eb64fafcd7138fc6c175ee77a36906ddb87cbf38d0c55e25100cf8ea41fb6baef7b02760c8c9485bfaa09d0358e8eb223fa1d55152fb9ff7e088b204ce6045c34a0ee8c0f6a0a78cd9733678ecdcf3f6e05]
def finTU_5_20 := [mkFTU 2 3 5 0x63ab97d334986bf08957d01384d2f2b,mkFTU 2 4 5 0x36e2de594c41a6dec9b9a4f7f4543d45c4b,mkFTU 2 5 5 0x327c5dc139d0c4e992486fe399e49977ac2bfc7,mkFTU 2 6 5 0x14a3fe9463510347ab632b5bc11acf732365b4303eb]
def finTU_5_21 := [mkFTU 1 39 17 0xa66e3b379e010f543b4bd09cef5d136238452559ed59a7e882e85f1d3bd73beaea5ea9ed009fc2f149cf3ec22e7c7fa2def71614308c1985dbde9d49969dd05cfb3a8964793fba8ad6e05b378de899ee6474f2145b13c6e04e82120957672da9a4fccce5e5b6bbd0c25e7fa2e739c2778ab5ad3a6a04ef87a11cdf7a647706997200ebc84dde854c6e675ca2d9a]
def finTU_5_22 := [mkFTU 1 45 17 0xdb29df17d0ec0f607b38580c84bdda6924f2881a8fa86e4248b9aab109d5972261284af00da1d2ad76bec7a3cf701ae6041d2a6a6c07d89b8d915d3a5c293b5797d568795a95601dcfc18f240ced4d230ff25a1056482db06b771e0daa900ee481ae7be305d31b29b826ceb793e34d37cff4cfc0bd28de15a18e6426d731341b3478b16c69a600d38f11e9c151807cc5a976e17d44a93ed290c8b1af1da0e]
def finTU_5_23 := [mkFTU 2 3 17 0x2171548fbd3c14fec3aabc73fc1a117581a8995c1c96891580d7e9a9901dc203a2287b9de2d46441812ca2f986d1ab19494d]
def finTUM_5 := finTU_5_0 ++ finTU_5_1 ++ finTU_5_2 ++ finTU_5_3 ++ finTU_5_4 ++ finTU_5_5 ++ finTU_5_6 ++ finTU_5_7 ++ finTU_5_8 ++ finTU_5_9 ++ finTU_5_10 ++ finTU_5_11 ++ finTU_5_12 ++ finTU_5_13 ++ finTU_5_14 ++ finTU_5_15 ++ finTU_5_16 ++ finTU_5_17 ++ finTU_5_18 ++ finTU_5_19 ++ finTU_5_20 ++ finTU_5_21 ++ finTU_5_22 ++ finTU_5_23
def sps0D_5_0 := u0DChunkGo 5 1 0x12e53c5a7b5e2c249a31085214aa9337143e6ed964efd69cfdad41
def sps0D_5_1 := u0DChunkGo 17 1 0xe0645bdc79c8addcf29a3f2eebef28cff0f66bda06fe4861fa2e39e042bd8641e2050504cee74433635d312e6a8d2eddc5f3379ea81eb8f5283a173d22d4f3c195767b47ee92ee530bf1b19512f859cd25d8d210d93a23b303ab717774f7022692040f3d5b63b3
def sps0D_5_2 := u0DChunkGo 29 1 0x3ec06d391501bde9078658570caf89f879de2dc37bc43a32a558220564607f3073048d2ceb91cef6ffeab235bffd62f996c5ca808241015d0797e6fc916cb6d7d82e2a8c015250e9f8819dcb459859a438f2c9170687ff2895a40fd
def sps0D_5_3 := u0DChunkGo 41 1 0x38ccd656617eb7953d09fb1c22e35993ba7637713b1ec790f4a066db38650f1b3090067b3b295a6b157566a0a570b9a7c8a6034d51173f764fb14b457ca0a39752781c4ba2faeae90e9dec5b51269c857313a252ec64dd61989d07508e40dee987
def sps0D_5_4 := u0DChunkGo 53 1 0x128d6c446b85cfb2c7d10dbd08f9fc8c4eab1325cc7f474c685ffa46ecd7b286ad801172a2725af896ee3d15c663958d99631014c18f343ad4affa7
def sps0D_5_5 := u0DChunkGo 65 1 0x15865d7241520453cdca09b1b652900a27245418caee5a052b3974dab7df5723634c1c8a04607
def sps0D_5_6 := u0DChunkGo 77 2 0x86be382020c67274c1848126319e42c9fee012eae123c623a1544ce33a68f7f28877b83cd6a6a0408b4bea4ca5aece33622a51552b087ff31fd61e26439
def sps0D_5_7 := u0DChunkGo 101 2 0x422cafc49410c33a748fc3dcc7768a020764314b7785f7e03680fbd6178834e5ead074ef1cb5d20a3d7789f90876513a73a7525903c88a956277
def sps0D_5_8 := u0DChunkGo 125 4 0xc86299424ed6bee033b95986049a437b68189d36fa470f053376b3e1f0aa28e1dfe895cfc88a5c084cd487b762ed6bc0e59f20fadfb46b55cc5875888a8e09fd8bb8e20c11c6308c9d
def sps0D_5_9 := u0DChunkGo 173 8 0x265e884098a57d1912539d96ab3de96a8164ff42f46c950772d71261a74f962b9cf5d910b7dfcafd65bd1549b26e0dd554ef997f2a0cc40629b3b8a025039cb09aa67ce88b80d05683bf3f98755bfab2a080b7fb3b
def sps0D_5_10 := u0DChunkGo 269 6 0x9283af36421686ea7a7a9d0c4732aacb18785f3655777fd
def sps0DM_5 := sps0D_5_0 ++ sps0D_5_1 ++ sps0D_5_2 ++ sps0D_5_3 ++ sps0D_5_4 ++ sps0D_5_5 ++ sps0D_5_6 ++ sps0D_5_7 ++ sps0D_5_8 ++ sps0D_5_9 ++ sps0D_5_10
def finTU_7_0 := [mkFTU 1 0 7 0x30724ff9616fb7bb434ec3d91,mkFTU 1 10 7 0xed1f9578d026a8996bf8bee9da05bff7b5b58d475e3f8d74a995fbc7379f335e5,mkFTU 1 11 7 0x1de599f9b56b7ae0da17371ec67a34f5a0f3ab8cafeb53c546d00af6797cad9e7c2145,mkFTU 1 12 7 0x810d0062fb03511cb54408e37b904be613cb404aebf33978ef302630bc10ff8b61c77c9342]
def finTU_7_1 := [mkFTU 1 14 7 0x101dc271fb020ce9fd4961f994ed59bae7a6de08886fce7bdacc4814f01006fa2e4fb76b94ac0ec3046d,mkFTU 1 16 7 0x2d749b7d5b4ec14c4a28cd87e42719c522064b2554939ee3f8877b48ab96c3ca3ba9d7028956bd45082b6b2a813db]
def finTU_7_2 := [mkFTU 1 19 7 0x53c72c010e4fa7433bbf80e17495ddfabb0995844f5e9755e999f53f4bee6c66e079a7ac1eea10dbb0abeb1d55ed2834eabf0753c97,mkFTU 1 1 7 0x13a0ec88731f4e17dc41ee15e8c3f]
def finTU_7_3 := [mkFTU 1 20 7 0x139995ade3b5bda50102053745634f344bb9ceac7c7076fd2e346e51dddb92b40f374580d9cffdb04cf3cdb6228b0d6ba6b90d4aeb1c31be,mkFTU 1 21 7 0x35955ef18e987a2fe61c1852d170571356ca13b946bdfa5e7f9de63c3d13b1aaba12f896ca649ce45e38da8f76833c5504292164a461215b76c9]
def finTU_7_4 := [mkFTU 1 23 7 0x313030e05eff0a0841eb55dd4aca62eeded91470107193c36116a0bf91b992f3415b03a0ff789c532215d46033403ad2add207a5da544acb346224cfcf829d,mkFTU 1 24 7 0x162a3f4215129eced791e6f837ea13318d94b5b0bb9908a247519fc5fe7d004bf2a98bbc7f484c8d9a7b77af234de9c6650c6ac88dba281ec7e9a8f4dfdca6d26bd1]
def finTU_7_5 := [mkFTU 1 25 7 0x15b84360e24a49fdff11d4dfb18361438b3171aa78ddeda7131d385799ac08d4434c2d926e4396105dc2e4a29bd3177f3076c508f4d4925057a3cdaf5ce52849b5023b35f,mkFTU 1 27 7 0xab249f2fb0bad7d9538801fc175ec6eddff3d99ae589b8f929274a478ea817d1969f030c8e6842de4b0719a631671d8371fc912c8eb807a10a36847dc7e1086dd5ff2de930594f1b1a]
def finTU_7_6 := [mkFTU 1 29 7 0x28d08fa415043cee214522960d7696f79b5ade5d340cba674e772eeb5718e6ff5d1da5de5479f30d41d7167e7ed05cebe20fa0b27269ae3b14171f5eeeac4b1a67ccd4e9e7952cfa03b5414907737,mkFTU 1 31 7 0x9ff02a579f70c13f8ee887f342a01e83e91c247b5229c6136ad7196f4141b3b1904674cb1e32d71788a47161baf6d705da1f20d908149d642073df1f39d004f16b71371cf9072bb5cc577108c17e056918e3280]
def finTU_7_7 := [mkFTU 1 32 7 0x6c2a706358c400da8208e41bf1ca1ff8e254a9c3304bb5bde8e10e6df9785271fdd79fbb223ed07ff901bd4ce69ee6e0066ff32b7e3de4c3909a1f100ab5b22064389b6c1e27562ce12ffe5f29663097a2f2113d9cc1]
def finTU_7_8 := [mkFTU 1 37 7 0x2a683719924f5ef9546cef511f73d834a45c35f76a21e6cb7a91443a640572844c7824bd6c502527127bbb5d2ed114114fb4b7f3ca595fe429d2ca26a2ea7266c486737c7e621367bdece6b4862b8791df0526aac8b1105a5c0cba0d323f543253b8c80]
def finTU_7_9 := [mkFTU 1 3 7 0xb2d05eb602a82195e141b658ee930b4871d]
def finTU_7_10 := [mkFTU 1 43 7 0x650a6f913ff4807f98f4c2bf96e5bdfe2f0775f0f77dda37d8e848186200861402d64a1ce5a9886e3d56a9d6a1cd8bd7920b671d0a447c9d1f19ea8b2d9284a9e86f825810a4ec0c378d98a9155e949881e56ef9c7519a3f8319e41072fbe3d1bd9b9bc13d7211a26c7cf0ccec0ecec9d11c686]
def finTU_7_11 := [mkFTU 1 49 7 0x4abeba41bc71329ad2098c2d7d2fcbff1702ecb8b13aa1ad7259e35681f948d7e4a4de5d220433b48f9a050c4e22cad599976d7e09278aa45944b57e6253532a4f38a0d6170af525bb61c74ac9486da78c287a815f25760d89f5a3a3b751e767d5753f94fd02683a46067665f4b6cdf9d1e3c1d69e010e8cc198fe66f09099288cc33f2b]
def finTU_7_12 := [mkFTU 1 55 7 0xfb180d5b1ef313e788a74f567174f9fc644e53c41452e99694dabf7bf36b1907e72a003996f86ab5d378cf2893566dae8189620463d63a8a50c7c437b6258ea69196bd44e117556e6db3722449bbda6d702c3797aac8110a28af5fceb078202ca43943533e4d384ac30c45017fe8a4d90bf81c9e9976a8beb2f68a7597d8d1017cf1fd9c5ea00313a4b7ef206c2f84da4acc3955e0]
def finTU_7_13 := [mkFTU 2 12 7 0x986d13914284e4930c9b98d17a09b48ba1b46f9b5919759257b511a8cceb8559d5e125232a73ba86,mkFTU 2 14 7 0x1a5cb7127618e26f786c40090e51204db09616aeffa80842e18b415ad61755a35e5c2199f6452e96520f6b0707,mkFTU 2 15 7 0xd1f8b444109ad5aee82858a48374cc8e64a898c7354e5bc76d05176f3680ce1457a28815008df033e55d8d537f7f48,mkFTU 2 16 7 0x7002a2926c57d1502d6e826c0ba9d5f6b854d7977b08cd29c7019a0a8385ed9aa4d1ffc3812fa759796abac5c4328762611]
def finTU_7_14 := [mkFTU 2 17 7 0x1b233e3cc05d2de8cb7f42eeabab8da58700e5840179aebee1c00dd9984fcb74ef0b49437a8bdfc6bbef10258dc5484cc156461f,mkFTU 2 19 7 0x1067a2900aa6e7e3b7d3fba12765627a61d0517795e016404b5f9bd0f4a8bbb0441af78a7f0beefda6c23a5e2f37adf7e3f7a128a725c8d2be]
def finTU_7_15 := [mkFTU 2 22 7 0x57c723a1d33897683a456ed59c8e1929a02d48666af101fb2a1394acda2aa0c4f9806f46e7dc483d83ee5b8eb30e0ffe67a1504bdda750b51a59d94bd4d715d8,mkFTU 2 23 7 0x6e0900976936435aaaa1f23a71a3b52bc2cff6b0dd7e01fed8eeb10d9e6bb6c0b825170ef1ec89430d9c166e8ab28efea6c5211e1866b41c9b7601ddd0dc8af9fc320]
def finTU_7_16 := [mkFTU 2 28 7 0xa921771529e99ba00f7cc16415691e1f0b00ad9847370dfacda482badd5d233cedcf05f1fa291f3a0a8f94bf9c233e5ca52deb1397ccd7e5f162143d8d1d4ee45a12a8274bb2796cd808d21b45ea7e,mkFTU 2 29 7 0x17b088d824188e96147d73ff57c084ddf413d2f91dab3f7a077244627d52834c24a6cd502462f8aec971d63c0f87ca29a46a3b5b2d803e1f219282bead6577990f1fbe9f2c78a2b9ae7b110f6a7b622b4348,mkFTU 2 2 7 0x1c6c5a9030fd691831e56336f85c8956fe7e2]
def finTU_7_17 := [mkFTU 2 35 7 0x3f7b4a9e5d2cf5b8d5718e58ecc9ea8aa7de4e865345d0664a3ce6a04f5397e4dddbc28147635e0daec3c9b1560e2bf256ce3e1b095ca9db379ac3b69656574734f6ed91be9abe49e8a3d28b42863fe44765ffa879f7cd390abf1188c35b0be3377]
def finTU_7_18 := [mkFTU 2 3 7 0x4e0729d2f27cc2e9cf001022da74ec3c1dcd36ca9]
def finTU_7_19 := [mkFTU 1 37 19 0x286b26172c498d0a060f55651238f2ddae8db2c0bd9a07d4d3d44e39975c62d0e61db52c7699e0571fa0263970c12d751c81221e93216fe9f8acfa45e9f5a57090de73000ab16700ed60a51be2848c110c24e081ea17526e608cf4e88abaa17bbc459d2d9ce6f0e9d671509a17936ac9828e3b32e3ddb2fc9dcc655ded06d5bb357261b6f0f5d51c37d2abe8ae9f298]
def finTUM_7 := finTU_7_0 ++ finTU_7_1 ++ finTU_7_2 ++ finTU_7_3 ++ finTU_7_4 ++ finTU_7_5 ++ finTU_7_6 ++ finTU_7_7 ++ finTU_7_8 ++ finTU_7_9 ++ finTU_7_10 ++ finTU_7_11 ++ finTU_7_12 ++ finTU_7_13 ++ finTU_7_14 ++ finTU_7_15 ++ finTU_7_16 ++ finTU_7_17 ++ finTU_7_18 ++ finTU_7_19
def sps0D_7_0 := u0DChunkGo 7 1 0x3c61a044ffab8d5f8731cf95bc34692b399c2cc4559c61a1766144db8537a5ffb4ef5e101db7ec058dd9ead352c22f3227baa35d3660347a57b
def sps0D_7_1 := u0DChunkGo 19 1 0x13c7919b13d0c9b8574b0c110ae7d0590ea2e97c1eabe7114df03fb9ecf3994952e6020f52a980df28abd13e5ce5180e87e29d35f1cd4921fa8f77cd8f39d3f7608ec9ff17b65a8dee1d8737c11bbd800b669644d194ede0b8e2cf0deb2bbb823ff91c4cbfcc19ed65606acca61c44eb8f08939a7
def sps0D_7_2 := u0DChunkGo 31 1 0x53902d2331c659b7b4e1f5dcd529ddb4a1b2cea17c4daaf0a7bbe76ad600c5a2e45789517b4175a5fb2caa4e1fbc5e6210e50f93569cb57281f853b84e1860ebede25168abf90bf437eac76b8f3183d45bef8ed0b143
def sps0D_7_3 := u0DChunkGo 43 1 0x1965832c24f19b123e6ea9652227ff20eef2dae84f1bb22ade6eb97ee23d8c0d05720bc516bd9cc3e9a04b827819910ef93755ed6a662f2d7dcef1376f3d3d
def sps0D_7_4 := u0DChunkGo 55 2 0x2fad91fcb5c5287a78ca8e54125c66f330d6141575f4cdf11a9d44d9f1da3a84e747fd7a728c668790583db709cb3bfec3e305d8f0fde2e08d8287a8dd6156855093b0db9384da6d3116106dc4fce08c35
def sps0D_7_5 := u0DChunkGo 79 5 0x59adf26491473289c68b45be3ae1e675a498b5baca8ca12e2647dc4bf24b7d3b5b579c8745ec58f27df1b44ddff02f10e73d7ac680a62177bb7e6dc4d785c28e22b00746925dabb6e5d81d69a299bda4b68ecc9f8c91e384497931982c134c048e58d0cb
def sps0D_7_6 := u0DChunkGo 139 7 0xaabe2978150d0d595b35354f7c8e5e22126d24d6b4b1915d468d0bbe101799db0f15677660bf7a98229710d41289d3d3f27fb691cfd1d81a567f727a1d633317e2e3ec6f1a4f4ab3981f211ae8b3826e4839b690833a160949ae40e757
def sps0D_7_7 := u0DChunkGo 223 9 0x40be37a90e6476611a4695e13d2bf2a26f619a31f83fb78e16c40be181a158ca0e44a851ff56dccdcd147bd861c431b5d3befe744d29edbf95165da476fb4b81b76d19197bb82f9460ca1d5c2744d6968dbf405804633165571613a877e1b15cc56ebfacc2720eee52b
def sps0D_7_8 := u0DChunkGo 331 13 0x32201771113ec885e69692573bd00b1244e0bfd3537fe3b416440a1008fd8773023d32a9e9c12c42c66a2083df39c6eb5272c0604aee5cd4bad6e58e2a4683a163eb6cdeaa9ea648f043974d593
def sps0DM_7 := sps0D_7_0 ++ sps0D_7_1 ++ sps0D_7_2 ++ sps0D_7_3 ++ sps0D_7_4 ++ sps0D_7_5 ++ sps0D_7_6 ++ sps0D_7_7 ++ sps0D_7_8
def finTU_9_0 := [mkFTU 1 1 9 0x386a3a6ef3d4e486c336db6866f739ed9137af4,mkFTU 1 22 9 0x3850556d7542066d2bfd3922833cae1ac30d6aad0f21da483c935ea385710eb852cf728caae2659c978ea0430a3c4471288b9676cfb3a62e8c9fa1a28c737d6688f7813]
def finTU_9_1 := [mkFTU 1 23 9 0x2e5bbe854164ace9555d9d4664b436b63eea2c12f60b70f7e043ec0a40eeb1d2fcb8118fdd76fdbd2152e5206512f18c4e25827b05d7315a081cfcef19e72b32742e3a8e777e,mkFTU 1 25 9 0xdc1c02d766b001722a369a4e95a9c9ff99ff46fbf029d32f299341157ee469528e6e70afd715caa7c096ef6c05a0689174772fec7bf61f92c98d57b99c4715d8a523e190917d3bf4c8852]
def finTU_9_2 := [mkFTU 1 27 9 0x843987bb5f6388da6639ad2bf5e9c70a7c4236669deea510e82ab2c31c88e5af410aa5c3692c602531ec34c0b7fa4a2fe83496906296e3f0d5042358d3b28e0351a2bb4f191cf3b32cdfd6df3d3dfc7f]
def finTU_9_3 := [mkFTU 1 29 9 0x1183eccd9573e48b4a6cf6efc292b6c710a812b2618728b5eb864d152d2b5d1c59434461c7851882c5eb9e6ecf75c0c280a146357bdbc2077482b298e3d39e61d191569d002f15ccea089ab74d2d85e97e39c7a85f8]
def finTU_9_4 := [mkFTU 1 30 9 0x2463502aa77aa37a752ec10c3e5d9966fc03365e60b5cba8632032622f7914eb777e0d93189486cdd9f87c4884521e0be9c696eaa5d74b71cba27a163a55c8c48dd56e7a8cd58525e49922091c548955de10fbfe60488e8d]
def finTU_9_5 := [mkFTU 1 35 9 0x6e2c7b3ddafec63e802ff3d93d1e8ece8d4abc638f8f2b648170a92659c61261f56af6ac90040933099667d77897ba4237513c782c613815b62443bf3a72d39f7659060cc44352404fbe6587460ebdc594e7ff1a4e50b1b32614b399801cd7cf1dd791219f]
def finTU_9_6 := [mkFTU 1 3 9 0x4ac78decddc02316837dcab4907e020bd993af856be7b05]
def finTU_9_7 := [mkFTU 1 41 9 0x69228377f1d5bcacfb3cb9a49d05d9ab87512f1d78f7e7910a962061cd58a93c393ed510b1d4423df5c825836847b417c8a476cea8ab3c8111e08e05e2d1ce886f62da8ea85ba85f9c805af9dca656f05f0a5aa06bb285606db8b5b382f83b526a7433b0a784d18407501de8f7fa1da584ef12ef2d]
def finTU_9_8 := [mkFTU 1 47 9 0x118d0bd6dc53fe0e4bb4fa57dfdaecd4849c53b099feb13b4f567c4a33f2a8525ca964bc006e22244c24046f01ba5cb10746ea41fca981b3333d7dbd24235149d3ee326963f80b2ecf7c15d706f6d10a087a2251571d83bfd4f0cf12e3cd0a9552b7fc548e7e5a67741e9fc831c036c2c644a89f4a409b5812979c632c1cd3a6865721f414cf]
def finTU_9_9 := [mkFTU 1 53 9 0x451651c8f2e2e4aefd3efb35418f6f0e97c02b9210a03eee50eb330d44c2a6a7abb1645f04f8e98e9ee4680b2d73f1dd4c7084e84273b7d8b63c9fe03e11e14095fecefb2b6f6a82b117a5a30c638d20b37aa1f07b3112990e656b11e3dbdf44e4aae005a0760db737a3a59a402602d1169d79d2e52461e1c719ec27ba7e7f8957ffa5d5594ba1a1d774a75f2fba454340775dc48bf912]
def finTU_9_10 := [mkFTU 2 20 9 0x963d9021a62c56f360cf76e61dfce6fdb32e85736369dfb30cc4bd408a4d27875db508dd8f673a60413b35b265685c9543253368b3b211646e472a164c4c2696547,mkFTU 2 26 9 0x5c29a4e5b9e1ffd0f5e3ab194401008463db5b4d702eb90c180acb7baeb77d8a619a8d61361c5c387a8c983e749c950345a832f55ffbaa4c2c94e2ce16bd891b7425cdca8eca9c09e4293623b10bd99dbc]
def finTU_9_11 := [mkFTU 2 27 9 0x51027648293cac428656f7832f74a9dd5abceb540ece83b3987562168c7d561348f237a2160ccd3f3bc491b946daf0d83de9b2e91f7c48526788694635a477a8ee52e4b3228e5569b480dcc2c607a2b13c91131]
def finTU_9_12 := [mkFTU 2 33 9 0x3a6bb6afc20fe87d91e81c43b5c6fb0f32df2e4a9edf2ffcca217cb438efc3a7d90d333c9eac0134a2f9bca4b3b5b970a4eb6c2cf9a058f7e6c94cb33e2b5e66d8a736bb204a77403a0db1a49a8d1654c75a109031bd67d5f5bf613ade591b215514c29]
def finTU_9_13 := [mkFTU 2 3 9 0x86d91cfa178f24cf1b1dbc800da65672ab1e88812f2fb53a97ff]
def finTU_9_14 := [mkFTU 1 47 21 0x62576cc20a45cc80323f1701412e2deb30788d664033a5590dc400885d76a305e5d304d0cfca6f1b1f135bd7c48df81c4a2af79ed0394e73f924c7efcd4d0f0603780e4616634435591ba6185f4cf2628433eb0b4514b1dc185581b019a9d915f7d4af84124c9470cf795bf59162e4f7073e416252bee05b6625d3d1c7c07c86db8e165424634f7d50337a1aa23a073d8209c26180aa360f79ba0f5f74608223032b820b76528bfb852be10bc2090956ad002368]
def finTU_9_15 := [mkFTU 1 53 21 0x5ea0a4e8bc086dc17509db51684806563ac9c9d362848429c77f669f3fe1b2068589a793ddef0673455a790372983db6c679fd1d6c8388c4af5641662f4a69f94a2ff2304c4e7ad4ddea944acd7bf5ddda544ceafde18c3806175b17162282224e7e68347b26f8958585d2c79e64d19c9da68f46c7b5fc10030fb9845b8d3f105797ecae93aef3c4f2097ce0be961e9310a3a16f21d78c34fcfde2a8c517dc71e81f2c1fb529462e19e36d1d8462fdba43225f178e5ed5c2380c209e08c6724ccedda729b53]
def finTUM_9 := finTU_9_0 ++ finTU_9_1 ++ finTU_9_2 ++ finTU_9_3 ++ finTU_9_4 ++ finTU_9_5 ++ finTU_9_6 ++ finTU_9_7 ++ finTU_9_8 ++ finTU_9_9 ++ finTU_9_10 ++ finTU_9_11 ++ finTU_9_12 ++ finTU_9_13 ++ finTU_9_14 ++ finTU_9_15
def sps0D_9_0 := u0DChunkGo 9 1 0xbab5233533ba388c261b1cb5bba461837ee237b6811bb2db6758f90118b050eab1442dabb179d5e216151671a54f10e4ace3266af66569c7de4ba316a971ccbbfb9e0f068c7bbe708d11c6a44926ad0aa40fcd5fbc4df3d2f14bb
def sps0D_9_1 := u0DChunkGo 21 1 0x112fccc2b2c7e5b88a6621c248b2f175eba0404652f136c8cadc5c07a38cd2da5729a254d2f8e97088c6e9ed24029b372ee6db71931034b8dc565f21b78fd351d9bee7cd262f12d4ae3cdb247f311c0f657ddc4574193d0f2eb942ffb8565c19b7f12aa258128dafb249592bece3f75c7b0a8b642e4d3c57392359f5482707337e1ffbdf9e627
def sps0D_9_2 := u0DChunkGo 33 1 0x1d57bf2c1389dbc26d101ede688a8c0bf1d50ec4d0ed5008ccabe7363dfd8972355f8e912c030b98749b5da2456b0963c96043c7ba8631417cfff32a2d7537d8f2b23c0f49c2cdecde33199d1a36547324c8dec1e7ea3e3262702c808f9bd10b4f0d60c32375ff515114ff0510b32e87b39723d2570beb39c5b34a719e1415bfd
def sps0D_9_3 := u0DChunkGo 45 1 0x3073855b26b042980481802020cae86b7d615291af5795290fe3fe69c750ca4ad04fec9ebbd707c07ad42fe19ca98696cf4dcdbf37dae4006f09289b1b74e4e958da51cdd83e541e304d13c2445f8c112bb5a5bcd4d7759336da0e38062f791a9011f9ef729b67768bb4b1a8ebd0f1d72c2021d280b4c20c10799abd3677c7db236f9930219
def sps0D_9_4 := u0DChunkGo 57 1 0xd9cddc56f579e31a2c0e087c785e9c9c9c0de8c8c53e1d6b187989bac47b2b243b626507170a39d32fcf335becefdc3784cde16b18fc96850e9606fd7b6e4abd9e4f8c12799bd323962a94e1b0a139b8a077d7f22272fb02031eaad60b1627ee3d4bb8d983c7544c9edd
def sps0D_9_5 := u0DChunkGo 69 1 0xdff3c74c0baa4c5c0e341fe536e382659f34c83f7ed87e4c64218cedd6e39abd0493777d49fcb416d06046c6065cbd533de4df3b9d7778dd604e983c57a2a4f4a277bb28a25d379782b2bfe14d66b0f481a6d74a9f6e03010e7041105c51b637bac6589ce310b7b7c4792b7c9e7ffdc75c87abc1faf3ee0af03e53
def sps0D_9_6 := u0DChunkGo 81 1 0x13b2ad9d9246566f91d49bce087412869109e25c99f85ccdd3f961c068dbc16f02cf369e8b0d79a3f87405982f5a4752067df6f16a569556c98b496a5fb86806b9b50f421cac08335dbc1abdf38ee8b51b51ea753eea889751a59
def sps0D_9_7 := u0DChunkGo 93 1 0xe79d5a885996f71e592d394acd2718bd942a1a729f2fc7ebfbb3e9826bff6b42a2da8212a6208fbf08f208a2dfcfe04e125f4525f194bc0172656f282c2dda1c5a5420faadbc24ec71da34d44669
def sps0D_9_8 := u0DChunkGo 105 1 0x51abc06ffb65e90592bc45a9203409decbf2fa0715049b97c24e1851f6b92ec22633dd4a55d85f950c05ef7fb1a4eac59892b2049e24d0c46fc12e0494ca9fb832982d699e5776bb3d27211ac0da146b0f3a813c1f6e8164d9c5d24766015
def sps0D_9_9 := u0DChunkGo 117 1 0xb258f162cc89ccbc9d943a9b9506e7960919e1797d6009c7ee34f3e7c5eb59d8754eb2560de239e0b690b516b73e0c5cac4bde3ed1b375285990dc8f9af9ef2ab1453f2804f93f4b7c08123a85e0d79
def sps0D_9_10 := u0DChunkGo 129 1 0x4028e4e88f10c7ddb7714ce66ce5cfe0a648b47be4917548bd45a52beb28cc67c798d94c9293c611bd7380be8eda5369fce91beefe3f2d
def sps0D_9_11 := u0DChunkGo 141 1 0x94013b5605380ceb15a36f33991b048d90d9e9b0f85b943648d03e2a69098cfb444631789f86860c784fd70e39bb2993dfc6b209ebbaad5758e5cdc49
def sps0D_9_12 := u0DChunkGo 153 1 0x968c17b490db0e34790477f701c7a2f79c0b697a92d7356cc4e9cda8fb7ec59a7b50a4cffc7803e697700268f604defe5ad5
def sps0D_9_13 := u0DChunkGo 165 1 0xc2659c27d0c22c2e41d17641e035355f677548e656e60397033291dc0575db7be23480c6574ad4220eb8c4c0c7dd9949a86fa58384d932b1
def sps0D_9_14 := u0DChunkGo 177 1 0x5faf165e79f1720f413eae1f2e1c5c330be2d0ac9382cf1ed328334233103719e54cb90b1beca333de0483def17c07991
def sps0D_9_15 := u0DChunkGo 189 1 0x69c92cca735117a3d28de65662a5f939d7882d934d30cf5d37815fd31f9047334fd5d6309e717
def sps0D_9_16 := u0DChunkGo 201 2 0x2189612b2ffb30df2c3b216d09b5cfb3cd44f61b0f2630356697dd2b1578adb7667c46238ebd09e6ff24a614713bc4157cf7d59a244a13cc3ffa88fc127ff5822edeedd79465d
def sps0D_9_17 := u0DChunkGo 225 3 0x63afd9eb072a6419993e0ed9711c0252a7a03a7402359d5f7578c0606750b456642c13c531f503b91167bb3e841e9b3c76e3ea8788d5c4ae7246c915a766965175eef09a0f7ac9c1afa7
def sps0D_9_18 := u0DChunkGo 261 4 0x2ddeff2306beb92845762f58c4f872163fb0303cbcca789a1032b4b1d4934a3c1506507ef02380727c3469db3e033af916f7f2726f73077bcb7557f32a13e301ba4ab91c8e5d64539d6edd3f
def sps0D_9_19 := u0DChunkGo 309 12 0x89b88409bff4e8eb79f97c6b9819f9459c0cb8624b6e3fd714727690f821b5ecf0584f86e7a7bd6ae74b8319b1130af5837e37a37c2f59516ae32a19ad3087ffcebe791a9d469966782c2235b45
def sps0DM_9 := sps0D_9_0 ++ sps0D_9_1 ++ sps0D_9_2 ++ sps0D_9_3 ++ sps0D_9_4 ++ sps0D_9_5 ++ sps0D_9_6 ++ sps0D_9_7 ++ sps0D_9_8 ++ sps0D_9_9 ++ sps0D_9_10 ++ sps0D_9_11 ++ sps0D_9_12 ++ sps0D_9_13 ++ sps0D_9_14 ++ sps0D_9_15 ++ sps0D_9_16 ++ sps0D_9_17 ++ sps0D_9_18 ++ sps0D_9_19
def finTU_11_0 := [mkFTU 1 16 11 0xd259340efa06fe8ed2446489e649cd96ef31e17e873da7efc9b59d52e868303b1a2b505eac06cc867efec32e2c8952013c4f1f7a3b7ad4b4e9388c]
def finTU_11_1 := [mkFTU 1 25 11 0x12ecf7293b0e264e160d98a0bb9ae3d7cc5a52e40c80e53435bb65fc5e3e9924dbbbba89d6f535df5a6eb8008209fba2eb35aebcf7a56668a47422df6462e5d55f35d89c25517f370572b18bec7a81de699b]
def finTU_11_2 := [mkFTU 1 28 11 0x6bb43c967cc21a2102d7d3c56d874d604b0eee372e18a93d2f91ed2473f5d187668671069300217f1b49ac6780912e7ba5d67cc7753d63fedc6b34efec805b68c520fc242c3ef6a46608ea1468bdcb02e7dbb802179c71eefab]
def finTU_11_3 := [mkFTU 1 29 11 0x1e50126a8f9502ee7aaf04cc41faf411d57ad20030126d636b51be631d706d6bd644af7caab2948cd3bf38ad128297891e17e6f492aceaad573cbea61dbe5b66fe9b3eea1b2d90aab8c7875a8793e5423e210d38d143bd273cd57a41e]
def finTU_11_4 := [mkFTU 1 33 11 0x266e705b29355ebf926b0f3269f22063abf762f15ad2c391a3801fa30ff7d7b902e8799b454d2b5654662bd0b5ef23d307d3a4b33b3a946b2e269a2926201e019d8ba6819617195ce07f91d1510abaabb3277b77812a81b86db105d5e916ac42b5f38bcebdeec2]
def finTU_11_5 := [mkFTU 1 39 11 0x1f73b0a3c7d53b8f96c5269a3cf9bfdfb19eb2e8bb427d5d7703e12cb5567e2c6657fdd4a04254e03d72d807fcfea1cbb4ba97207a67731727a9a672ead167ed82b62fc5be0909ed1e909b953aefe200ed90e187cac589a86e3b771eb5a6af605ccd519c0f1d5b11be988a8c282fef575f433e577401346]
def finTU_11_6 := [mkFTU 1 45 11 0x3c2a713b559ec5c8e4ca9f6947496a71bd5fb8aa50834504a25f735dee9435518dd8a8fe6a34b5f48ec06e4d4e5f62dde92b214804b516d2abd57047319c11f5f125766bdc6de864bcc083361468046114be6fe0be183f96dc9a4ce286ab7c2b1e4c65f3a0fa8dd065a63d29ff4abd17e9b45acc8faa7e8951ad53537f8952c9ad68609525b4b26f]
def finTU_11_7 := [mkFTU 1 51 11 0x5539313fa92d6d607f5f0da507335624a37bd07977bb883691cd3a289044300cc3fa3bca395c0a0b1df1407bd18e49553c0e699b63e4cbc40766db0b780a598a4e36039652c5f80655a6ff888924d993ccec60020ae8b4793915d089c12e7ecc61e049908739d19e608e7f220f78460cf7fafedf98a4ddbfa0c5ff2823496e43877d7e90935bd8b16784839ffede8eaaab1859752e644f9834]
def finTU_11_8 := [mkFTU 2 24 11 0x13d1c81b4595a4e9014dc6cebd0c795c5b05d49223c59142b638387d92c42dc19a01d3049b5df809f5fc2d51061d347569ec1e6f17d6f99410f68be14a65f6b277d537c530147aec51f2797c199670be9b342d]
def finTU_11_9 := [mkFTU 2 25 11 0x263457326e02824580ecb0a6b46f8b16a80ac5a3f688bee545ac68593da1e7ba973a657f5d434bb2d52a6c2d4c91d158128c4e28417ad7fc80f3ecb54477671c8990a6e53c6aca712953fecdb1e75d7cc9a9aadfdf9]
def finTU_11_10 := [mkFTU 2 31 11 0xe94401d015be9f7053ecf8d8ee4f751baf86ac2e4b6b7869a55a241f676990e3cc89b40c4e531d1b5101c58d8eec5553e96a7aeb1f0cc391dbd1614c2e607946f3fc17e63aa481fcc991daabcb19434107fdcf28e6c8f22f2829a16fff2b8c138adb1fe621]
def finTU_11_11 := [mkFTU 2 3 11 0x44e6d47589319b77772e8a9f4a5980670121708c0a040f7def39b954b45e094e]
def finTU_11_12 := [mkFTU 1 51 23 0x5e1d2751b3156b2821cab781898ac9b0185f623e522332ec0f710ffbf77533be47de2d6ebd5cb4801577de7ad54d4034e3f13aa6744f2eb55182e6f3e7765e5606ac27304ad67adf28aa59314790ed122ac88bb593a35fe845e50e570c3a4ebe496eb21da1e18b7fbac225e3a6cc726f13b1e1d3588990e8c44e88de330ccb938364aeaaf2db311879c5e9bcedc2d9f7fb6efff6cf607d761203464339d6939fb54b8d88ce443c062eb8c8c121c3a25f50ac4d9ccbd11cdfef8b576027a5fc65822b89f128ddd12]
def finTUM_11 := finTU_11_0 ++ finTU_11_1 ++ finTU_11_2 ++ finTU_11_3 ++ finTU_11_4 ++ finTU_11_5 ++ finTU_11_6 ++ finTU_11_7 ++ finTU_11_8 ++ finTU_11_9 ++ finTU_11_10 ++ finTU_11_11 ++ finTU_11_12
def sps0D_11_0 := u0DChunkGo 11 1 0x1ad70f18175367003e955fcb9c43c9c6ee87d73a04ff80620cf6cff3a0b24e43c6b76e8f794474c28a8601fa4ca8886fe96c15485b70d568ae5fa26a430bc5d929bf4c123b83bb297ba2383ed3d2b4fe44bfa8cbbffca2562f9f8fd
def sps0D_11_1 := u0DChunkGo 23 1 0xdce8587d86e2cdefafe6fb6d4f43c8237aff824a3d6d40a13275a3f5d578a42f90b9294627593aa2f9ef51d5ac024f09477d8f4e117023d032fc7095fc51aa883d2be839fd95b37eab9e45ddec0c3a3f683a6c1dc35359bbec00dd091
def sps0D_11_2 := u0DChunkGo 35 1 0xcc02d06a881ac0335ec13e4ae8d653da8a7989b76fc9e21728597da1a0865529f6270bdcdc79d54a3891a734f6b93257ccb381b692c920907
def sps0D_11_3 := u0DChunkGo 47 2 0x189a541e911d67ea6a8657526a76aadf7e83a003259382cb87f594385a7453e3e17e1770ab306feeeb1244a71f0e5b2d2a775892cf3927c96b10acf766d24e6ae468f80450f3c4a2187306cb
def sps0D_11_4 := u0DChunkGo 71 2 0xfa28adfcd1ba8bcbec1086e0fd75ebfd69eeabef8ae881d6bf0e7d0da9837d87f790595db5efad819f313203abb368e53fb8369076e444ecd618a1462a2115bf3302f
def sps0D_11_5 := u0DChunkGo 95 14 0x5e8a09cb851af3cd4d74f49c9399c7ae2fbc9174b1ce74908c35b07dd9353dd101f0fa5fb6acb58c7e35742e5a78284fdd638708072ac50eee9f47b554d9d35d3fbcdcfe08c5b740a880a2498e065f59f123ca7224a3ae50b3e1ab3c5f917f07271e1c5
def sps0DM_11 := sps0D_11_0 ++ sps0D_11_1 ++ sps0D_11_2 ++ sps0D_11_3 ++ sps0D_11_4 ++ sps0D_11_5
private def bsP_0_0_d : PLift (OkBS bsP_0_0) := ⟨by decide +kernel⟩
private def bsP_0_1_d : PLift (OkBS bsP_0_1) := ⟨by decide +kernel⟩
private def bsP_0_2_d : PLift (OkBS bsP_0_2) := ⟨by decide +kernel⟩
private def bsE_0_0_d : PLift (OkBS bsE_0_0) := ⟨by decide +kernel⟩
private def bsE_0_1_d : PLift (OkBS bsE_0_1) := ⟨by decide +kernel⟩
private def bsP_2_0_d : PLift (OkBS bsP_2_0) := ⟨by decide +kernel⟩
private def bsP_2_1_d : PLift (OkBS bsP_2_1) := ⟨by decide +kernel⟩
private def bsP_2_2_d : PLift (OkBS bsP_2_2) := ⟨by decide +kernel⟩
private def bsP_2_3_d : PLift (OkBS bsP_2_3) := ⟨by decide +kernel⟩
private def bsP_2_4_d : PLift (OkBS bsP_2_4) := ⟨by decide +kernel⟩
private def bsE_2_0_d : PLift (OkBS bsE_2_0) := ⟨by decide +kernel⟩
private def bsE_2_1_d : PLift (OkBS bsE_2_1) := ⟨by decide +kernel⟩
private def bsP_5_0_d : PLift (OkBS bsP_5_0) := ⟨by decide +kernel⟩
private def bsP_5_1_d : PLift (OkBS bsP_5_1) := ⟨by decide +kernel⟩
private def bsP_5_2_d : PLift (OkBS bsP_5_2) := ⟨by decide +kernel⟩
private def bsE_5_0_d : PLift (OkBS bsE_5_0) := ⟨by decide +kernel⟩
private def bsE_5_1_d : PLift (OkBS bsE_5_1) := ⟨by decide +kernel⟩
private def bsP_7_0_d : PLift (OkBS bsP_7_0) := ⟨by decide +kernel⟩
private def bsP_7_1_d : PLift (OkBS bsP_7_1) := ⟨by decide +kernel⟩
private def bsP_7_2_d : PLift (OkBS bsP_7_2) := ⟨by decide +kernel⟩
private def bsE_7_0_d : PLift (OkBS bsE_7_0) := ⟨by decide +kernel⟩
private def bsE_7_1_d : PLift (OkBS bsE_7_1) := ⟨by decide +kernel⟩
private def bsE_7_2_d : PLift (OkBS bsE_7_2) := ⟨by decide +kernel⟩
private def bsP_9_0_d : PLift (OkBS bsP_9_0) := ⟨by decide +kernel⟩
private def bsP_9_1_d : PLift (OkBS bsP_9_1) := ⟨by decide +kernel⟩
private def bsP_9_2_d : PLift (OkBS bsP_9_2) := ⟨by decide +kernel⟩
private def bsP_9_3_d : PLift (OkBS bsP_9_3) := ⟨by decide +kernel⟩
private def bsE_9_0_d : PLift (OkBS bsE_9_0) := ⟨by decide +kernel⟩
private def bsE_9_1_d : PLift (OkBS bsE_9_1) := ⟨by decide +kernel⟩
private def bsE_9_2_d : PLift (OkBS bsE_9_2) := ⟨by decide +kernel⟩
private def bsP_11_0_d : PLift (OkBS bsP_11_0) := ⟨by decide +kernel⟩
private def bsP_11_1_d : PLift (OkBS bsP_11_1) := ⟨by decide +kernel⟩
private def bsP_11_2_d : PLift (OkBS bsP_11_2) := ⟨by decide +kernel⟩
private def bsE_11_0_d : PLift (OkBS bsE_11_0) := ⟨by decide +kernel⟩
private def bsE_11_1_d : PLift (OkBS bsE_11_1) := ⟨by decide +kernel⟩
private def lowChains_d : PLift (lowChainsB = true) := ⟨by decide +kernel⟩
private def upChains_c1_d : PLift (upChainsC1B = true) := ⟨by decide +kernel⟩
private def upChains_c2_d : PLift (upChainsC2B = true) := ⟨by decide +kernel⟩
private def bsH0_d : PLift (bsH0.all checkBandSpecFull = true) := ⟨by decide +kernel⟩
private def regAH0Inf_d : PLift (checkRegAH0Inf bsH0Tree = true) := ⟨by decide +kernel⟩
private def finTU_0_0_d : PLift (OkTU finTU_0_0) := ⟨by decide +kernel⟩
private def finTU_0_1_d : PLift (OkTU finTU_0_1) := ⟨by decide +kernel⟩
private def finTU_0_2_d : PLift (OkTU finTU_0_2) := ⟨by decide +kernel⟩
private def finTU_0_3_d : PLift (OkTU finTU_0_3) := ⟨by decide +kernel⟩
private def finTU_0_4_d : PLift (OkTU finTU_0_4) := ⟨by decide +kernel⟩
private def finTU_0_5_d : PLift (OkTU finTU_0_5) := ⟨by decide +kernel⟩
private def finTU_0_6_d : PLift (OkTU finTU_0_6) := ⟨by decide +kernel⟩
private def finTU_0_7_d : PLift (OkTU finTU_0_7) := ⟨by decide +kernel⟩
private def sps0D_0_0_d : PLift (Ok0D sps0D_0_0) := ⟨by decide +kernel⟩
private def sps0D_0_1_d : PLift (Ok0D sps0D_0_1) := ⟨by decide +kernel⟩
private def sps0D_0_2_d : PLift (Ok0D sps0D_0_2) := ⟨by decide +kernel⟩
private def sps0D_0_3_d : PLift (Ok0D sps0D_0_3) := ⟨by decide +kernel⟩
private def sps0D_0_4_d : PLift (Ok0D sps0D_0_4) := ⟨by decide +kernel⟩
private def finRem_0_0_d : PLift (checkRemRowsFast 0 0 40 bsRem_0 sps0DM_0 finTUM_0 = true) := ⟨by decide +kernel⟩
private def finRem_0_1_d : PLift (checkRemRowsFast 0 40 38 bsRem_0 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_2_0_d : PLift (OkTU finTU_2_0) := ⟨by decide +kernel⟩
private def finTU_2_1_d : PLift (OkTU finTU_2_1) := ⟨by decide +kernel⟩
private def finTU_2_2_d : PLift (OkTU finTU_2_2) := ⟨by decide +kernel⟩
private def finTU_2_3_d : PLift (OkTU finTU_2_3) := ⟨by decide +kernel⟩
private def finTU_2_4_d : PLift (OkTU finTU_2_4) := ⟨by decide +kernel⟩
private def finTU_2_5_d : PLift (OkTU finTU_2_5) := ⟨by decide +kernel⟩
private def finTU_2_6_d : PLift (OkTU finTU_2_6) := ⟨by decide +kernel⟩
private def finTU_2_7_d : PLift (OkTU finTU_2_7) := ⟨by decide +kernel⟩
private def finTU_2_8_d : PLift (OkTU finTU_2_8) := ⟨by decide +kernel⟩
private def finTU_2_9_d : PLift (OkTU finTU_2_9) := ⟨by decide +kernel⟩
private def finTU_2_10_d : PLift (OkTU finTU_2_10) := ⟨by decide +kernel⟩
private def finTU_2_11_d : PLift (OkTU finTU_2_11) := ⟨by decide +kernel⟩
private def finTU_2_12_d : PLift (OkTU finTU_2_12) := ⟨by decide +kernel⟩
private def finTU_2_13_d : PLift (OkTU finTU_2_13) := ⟨by decide +kernel⟩
private def finTU_2_14_d : PLift (OkTU finTU_2_14) := ⟨by decide +kernel⟩
private def finTU_2_15_d : PLift (OkTU finTU_2_15) := ⟨by decide +kernel⟩
private def finTU_2_16_d : PLift (OkTU finTU_2_16) := ⟨by decide +kernel⟩
private def finTU_2_17_d : PLift (OkTU finTU_2_17) := ⟨by decide +kernel⟩
private def finTU_2_18_d : PLift (OkTU finTU_2_18) := ⟨by decide +kernel⟩
private def finTU_2_19_d : PLift (OkTU finTU_2_19) := ⟨by decide +kernel⟩
private def finTU_2_20_d : PLift (OkTU finTU_2_20) := ⟨by decide +kernel⟩
private def finTU_2_21_d : PLift (OkTU finTU_2_21) := ⟨by decide +kernel⟩
private def finTU_2_22_d : PLift (OkTU finTU_2_22) := ⟨by decide +kernel⟩
private def finTU_2_23_d : PLift (OkTU finTU_2_23) := ⟨by decide +kernel⟩
private def finTU_2_24_d : PLift (OkTU finTU_2_24) := ⟨by decide +kernel⟩
private def finTU_2_25_d : PLift (OkTU finTU_2_25) := ⟨by decide +kernel⟩
private def finTU_2_26_d : PLift (OkTU finTU_2_26) := ⟨by decide +kernel⟩
private def finTU_2_27_d : PLift (OkTU finTU_2_27) := ⟨by decide +kernel⟩
private def finTU_2_28_d : PLift (OkTU finTU_2_28) := ⟨by decide +kernel⟩
private def finTU_2_29_d : PLift (OkTU finTU_2_29) := ⟨by decide +kernel⟩
private def sps0D_2_0_d : PLift (Ok0D sps0D_2_0) := ⟨by decide +kernel⟩
private def sps0D_2_1_d : PLift (Ok0D sps0D_2_1) := ⟨by decide +kernel⟩
private def sps0D_2_2_d : PLift (Ok0D sps0D_2_2) := ⟨by decide +kernel⟩
private def sps0D_2_3_d : PLift (Ok0D sps0D_2_3) := ⟨by decide +kernel⟩
private def sps0D_2_4_d : PLift (Ok0D sps0D_2_4) := ⟨by decide +kernel⟩
private def sps0D_2_5_d : PLift (Ok0D sps0D_2_5) := ⟨by decide +kernel⟩
private def sps0D_2_6_d : PLift (Ok0D sps0D_2_6) := ⟨by decide +kernel⟩
private def sps0D_2_7_d : PLift (Ok0D sps0D_2_7) := ⟨by decide +kernel⟩
private def sps0D_2_8_d : PLift (Ok0D sps0D_2_8) := ⟨by decide +kernel⟩
private def sps0D_2_9_d : PLift (Ok0D sps0D_2_9) := ⟨by decide +kernel⟩
private def sps0D_2_10_d : PLift (Ok0D sps0D_2_10) := ⟨by decide +kernel⟩
private def sps0D_2_11_d : PLift (Ok0D sps0D_2_11) := ⟨by decide +kernel⟩
private def sps0D_2_12_d : PLift (Ok0D sps0D_2_12) := ⟨by decide +kernel⟩
private def finRem_2_0_d : PLift (checkRemRowsFast 2 0 40 bsRem_2 sps0DM_2 finTUM_2 = true) := ⟨by decide +kernel⟩
private def finRem_2_1_d : PLift (checkRemRowsFast 2 40 38 bsRem_2 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_5_0_d : PLift (OkTU finTU_5_0) := ⟨by decide +kernel⟩
private def finTU_5_1_d : PLift (OkTU finTU_5_1) := ⟨by decide +kernel⟩
private def finTU_5_2_d : PLift (OkTU finTU_5_2) := ⟨by decide +kernel⟩
private def finTU_5_3_d : PLift (OkTU finTU_5_3) := ⟨by decide +kernel⟩
private def finTU_5_4_d : PLift (OkTU finTU_5_4) := ⟨by decide +kernel⟩
private def finTU_5_5_d : PLift (OkTU finTU_5_5) := ⟨by decide +kernel⟩
private def finTU_5_6_d : PLift (OkTU finTU_5_6) := ⟨by decide +kernel⟩
private def finTU_5_7_d : PLift (OkTU finTU_5_7) := ⟨by decide +kernel⟩
private def finTU_5_8_d : PLift (OkTU finTU_5_8) := ⟨by decide +kernel⟩
private def finTU_5_9_d : PLift (OkTU finTU_5_9) := ⟨by decide +kernel⟩
private def finTU_5_10_d : PLift (OkTU finTU_5_10) := ⟨by decide +kernel⟩
private def finTU_5_11_d : PLift (OkTU finTU_5_11) := ⟨by decide +kernel⟩
private def finTU_5_12_d : PLift (OkTU finTU_5_12) := ⟨by decide +kernel⟩
private def finTU_5_13_d : PLift (OkTU finTU_5_13) := ⟨by decide +kernel⟩
private def finTU_5_14_d : PLift (OkTU finTU_5_14) := ⟨by decide +kernel⟩
private def finTU_5_15_d : PLift (OkTU finTU_5_15) := ⟨by decide +kernel⟩
private def finTU_5_16_d : PLift (OkTU finTU_5_16) := ⟨by decide +kernel⟩
private def finTU_5_17_d : PLift (OkTU finTU_5_17) := ⟨by decide +kernel⟩
private def finTU_5_18_d : PLift (OkTU finTU_5_18) := ⟨by decide +kernel⟩
private def finTU_5_19_d : PLift (OkTU finTU_5_19) := ⟨by decide +kernel⟩
private def finTU_5_20_d : PLift (OkTU finTU_5_20) := ⟨by decide +kernel⟩
private def finTU_5_21_d : PLift (OkTU finTU_5_21) := ⟨by decide +kernel⟩
private def finTU_5_22_d : PLift (OkTU finTU_5_22) := ⟨by decide +kernel⟩
private def finTU_5_23_d : PLift (OkTU finTU_5_23) := ⟨by decide +kernel⟩
private def sps0D_5_0_d : PLift (Ok0D sps0D_5_0) := ⟨by decide +kernel⟩
private def sps0D_5_1_d : PLift (Ok0D sps0D_5_1) := ⟨by decide +kernel⟩
private def sps0D_5_2_d : PLift (Ok0D sps0D_5_2) := ⟨by decide +kernel⟩
private def sps0D_5_3_d : PLift (Ok0D sps0D_5_3) := ⟨by decide +kernel⟩
private def sps0D_5_4_d : PLift (Ok0D sps0D_5_4) := ⟨by decide +kernel⟩
private def sps0D_5_5_d : PLift (Ok0D sps0D_5_5) := ⟨by decide +kernel⟩
private def sps0D_5_6_d : PLift (Ok0D sps0D_5_6) := ⟨by decide +kernel⟩
private def sps0D_5_7_d : PLift (Ok0D sps0D_5_7) := ⟨by decide +kernel⟩
private def sps0D_5_8_d : PLift (Ok0D sps0D_5_8) := ⟨by decide +kernel⟩
private def sps0D_5_9_d : PLift (Ok0D sps0D_5_9) := ⟨by decide +kernel⟩
private def sps0D_5_10_d : PLift (Ok0D sps0D_5_10) := ⟨by decide +kernel⟩
private def finRem_5_0_d : PLift (checkRemRowsFast 5 0 40 bsRem_5 sps0DM_5 finTUM_5 = true) := ⟨by decide +kernel⟩
private def finRem_5_1_d : PLift (checkRemRowsFast 5 40 38 bsRem_5 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_7_0_d : PLift (OkTU finTU_7_0) := ⟨by decide +kernel⟩
private def finTU_7_1_d : PLift (OkTU finTU_7_1) := ⟨by decide +kernel⟩
private def finTU_7_2_d : PLift (OkTU finTU_7_2) := ⟨by decide +kernel⟩
private def finTU_7_3_d : PLift (OkTU finTU_7_3) := ⟨by decide +kernel⟩
private def finTU_7_4_d : PLift (OkTU finTU_7_4) := ⟨by decide +kernel⟩
private def finTU_7_5_d : PLift (OkTU finTU_7_5) := ⟨by decide +kernel⟩
private def finTU_7_6_d : PLift (OkTU finTU_7_6) := ⟨by decide +kernel⟩
private def finTU_7_7_d : PLift (OkTU finTU_7_7) := ⟨by decide +kernel⟩
private def finTU_7_8_d : PLift (OkTU finTU_7_8) := ⟨by decide +kernel⟩
private def finTU_7_9_d : PLift (OkTU finTU_7_9) := ⟨by decide +kernel⟩
private def finTU_7_10_d : PLift (OkTU finTU_7_10) := ⟨by decide +kernel⟩
private def finTU_7_11_d : PLift (OkTU finTU_7_11) := ⟨by decide +kernel⟩
private def finTU_7_12_d : PLift (OkTU finTU_7_12) := ⟨by decide +kernel⟩
private def finTU_7_13_d : PLift (OkTU finTU_7_13) := ⟨by decide +kernel⟩
private def finTU_7_14_d : PLift (OkTU finTU_7_14) := ⟨by decide +kernel⟩
private def finTU_7_15_d : PLift (OkTU finTU_7_15) := ⟨by decide +kernel⟩
private def finTU_7_16_d : PLift (OkTU finTU_7_16) := ⟨by decide +kernel⟩
private def finTU_7_17_d : PLift (OkTU finTU_7_17) := ⟨by decide +kernel⟩
private def finTU_7_18_d : PLift (OkTU finTU_7_18) := ⟨by decide +kernel⟩
private def finTU_7_19_d : PLift (OkTU finTU_7_19) := ⟨by decide +kernel⟩
private def sps0D_7_0_d : PLift (Ok0D sps0D_7_0) := ⟨by decide +kernel⟩
private def sps0D_7_1_d : PLift (Ok0D sps0D_7_1) := ⟨by decide +kernel⟩
private def sps0D_7_2_d : PLift (Ok0D sps0D_7_2) := ⟨by decide +kernel⟩
private def sps0D_7_3_d : PLift (Ok0D sps0D_7_3) := ⟨by decide +kernel⟩
private def sps0D_7_4_d : PLift (Ok0D sps0D_7_4) := ⟨by decide +kernel⟩
private def sps0D_7_5_d : PLift (Ok0D sps0D_7_5) := ⟨by decide +kernel⟩
private def sps0D_7_6_d : PLift (Ok0D sps0D_7_6) := ⟨by decide +kernel⟩
private def sps0D_7_7_d : PLift (Ok0D sps0D_7_7) := ⟨by decide +kernel⟩
private def sps0D_7_8_d : PLift (Ok0D sps0D_7_8) := ⟨by decide +kernel⟩
private def finRem_7_0_d : PLift (checkRemRowsFast 7 0 40 bsRem_7 sps0DM_7 finTUM_7 = true) := ⟨by decide +kernel⟩
private def finRem_7_1_d : PLift (checkRemRowsFast 7 40 38 bsRem_7 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_9_0_d : PLift (OkTU finTU_9_0) := ⟨by decide +kernel⟩
private def finTU_9_1_d : PLift (OkTU finTU_9_1) := ⟨by decide +kernel⟩
private def finTU_9_2_d : PLift (OkTU finTU_9_2) := ⟨by decide +kernel⟩
private def finTU_9_3_d : PLift (OkTU finTU_9_3) := ⟨by decide +kernel⟩
private def finTU_9_4_d : PLift (OkTU finTU_9_4) := ⟨by decide +kernel⟩
private def finTU_9_5_d : PLift (OkTU finTU_9_5) := ⟨by decide +kernel⟩
private def finTU_9_6_d : PLift (OkTU finTU_9_6) := ⟨by decide +kernel⟩
private def finTU_9_7_d : PLift (OkTU finTU_9_7) := ⟨by decide +kernel⟩
private def finTU_9_8_d : PLift (OkTU finTU_9_8) := ⟨by decide +kernel⟩
private def finTU_9_9_d : PLift (OkTU finTU_9_9) := ⟨by decide +kernel⟩
private def finTU_9_10_d : PLift (OkTU finTU_9_10) := ⟨by decide +kernel⟩
private def finTU_9_11_d : PLift (OkTU finTU_9_11) := ⟨by decide +kernel⟩
private def finTU_9_12_d : PLift (OkTU finTU_9_12) := ⟨by decide +kernel⟩
private def finTU_9_13_d : PLift (OkTU finTU_9_13) := ⟨by decide +kernel⟩
private def finTU_9_14_d : PLift (OkTU finTU_9_14) := ⟨by decide +kernel⟩
private def finTU_9_15_d : PLift (OkTU finTU_9_15) := ⟨by decide +kernel⟩
private def sps0D_9_0_d : PLift (Ok0D sps0D_9_0) := ⟨by decide +kernel⟩
private def sps0D_9_1_d : PLift (Ok0D sps0D_9_1) := ⟨by decide +kernel⟩
private def sps0D_9_2_d : PLift (Ok0D sps0D_9_2) := ⟨by decide +kernel⟩
private def sps0D_9_3_d : PLift (Ok0D sps0D_9_3) := ⟨by decide +kernel⟩
private def sps0D_9_4_d : PLift (Ok0D sps0D_9_4) := ⟨by decide +kernel⟩
private def sps0D_9_5_d : PLift (Ok0D sps0D_9_5) := ⟨by decide +kernel⟩
private def sps0D_9_6_d : PLift (Ok0D sps0D_9_6) := ⟨by decide +kernel⟩
private def sps0D_9_7_d : PLift (Ok0D sps0D_9_7) := ⟨by decide +kernel⟩
private def sps0D_9_8_d : PLift (Ok0D sps0D_9_8) := ⟨by decide +kernel⟩
private def sps0D_9_9_d : PLift (Ok0D sps0D_9_9) := ⟨by decide +kernel⟩
private def sps0D_9_10_d : PLift (Ok0D sps0D_9_10) := ⟨by decide +kernel⟩
private def sps0D_9_11_d : PLift (Ok0D sps0D_9_11) := ⟨by decide +kernel⟩
private def sps0D_9_12_d : PLift (Ok0D sps0D_9_12) := ⟨by decide +kernel⟩
private def sps0D_9_13_d : PLift (Ok0D sps0D_9_13) := ⟨by decide +kernel⟩
private def sps0D_9_14_d : PLift (Ok0D sps0D_9_14) := ⟨by decide +kernel⟩
private def sps0D_9_15_d : PLift (Ok0D sps0D_9_15) := ⟨by decide +kernel⟩
private def sps0D_9_16_d : PLift (Ok0D sps0D_9_16) := ⟨by decide +kernel⟩
private def sps0D_9_17_d : PLift (Ok0D sps0D_9_17) := ⟨by decide +kernel⟩
private def sps0D_9_18_d : PLift (Ok0D sps0D_9_18) := ⟨by decide +kernel⟩
private def sps0D_9_19_d : PLift (Ok0D sps0D_9_19) := ⟨by decide +kernel⟩
private def finRem_9_0_d : PLift (checkRemRowsFast 9 0 40 bsRem_9 sps0DM_9 finTUM_9 = true) := ⟨by decide +kernel⟩
private def finRem_9_1_d : PLift (checkRemRowsFast 9 40 38 bsRem_9 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_11_0_d : PLift (OkTU finTU_11_0) := ⟨by decide +kernel⟩
private def finTU_11_1_d : PLift (OkTU finTU_11_1) := ⟨by decide +kernel⟩
private def finTU_11_2_d : PLift (OkTU finTU_11_2) := ⟨by decide +kernel⟩
private def finTU_11_3_d : PLift (OkTU finTU_11_3) := ⟨by decide +kernel⟩
private def finTU_11_4_d : PLift (OkTU finTU_11_4) := ⟨by decide +kernel⟩
private def finTU_11_5_d : PLift (OkTU finTU_11_5) := ⟨by decide +kernel⟩
private def finTU_11_6_d : PLift (OkTU finTU_11_6) := ⟨by decide +kernel⟩
private def finTU_11_7_d : PLift (OkTU finTU_11_7) := ⟨by decide +kernel⟩
private def finTU_11_8_d : PLift (OkTU finTU_11_8) := ⟨by decide +kernel⟩
private def finTU_11_9_d : PLift (OkTU finTU_11_9) := ⟨by decide +kernel⟩
private def finTU_11_10_d : PLift (OkTU finTU_11_10) := ⟨by decide +kernel⟩
private def finTU_11_11_d : PLift (OkTU finTU_11_11) := ⟨by decide +kernel⟩
private def finTU_11_12_d : PLift (OkTU finTU_11_12) := ⟨by decide +kernel⟩
private def sps0D_11_0_d : PLift (Ok0D sps0D_11_0) := ⟨by decide +kernel⟩
private def sps0D_11_1_d : PLift (Ok0D sps0D_11_1) := ⟨by decide +kernel⟩
private def sps0D_11_2_d : PLift (Ok0D sps0D_11_2) := ⟨by decide +kernel⟩
private def sps0D_11_3_d : PLift (Ok0D sps0D_11_3) := ⟨by decide +kernel⟩
private def sps0D_11_4_d : PLift (Ok0D sps0D_11_4) := ⟨by decide +kernel⟩
private def sps0D_11_5_d : PLift (Ok0D sps0D_11_5) := ⟨by decide +kernel⟩
private def finRem_11_0_d : PLift (checkRemRowsFast 11 0 40 bsRem_11 sps0DM_11 finTUM_11 = true) := ⟨by decide +kernel⟩
private def finRem_11_1_d : PLift (checkRemRowsFast 11 40 38 bsRem_11 [] [] = true) := ⟨by decide +kernel⟩
lemma bsP_0_0_ok : OkBS bsP_0_0 := bsP_0_0_d.down
lemma bsP_0_1_ok : OkBS bsP_0_1 := bsP_0_1_d.down
lemma bsP_0_2_ok : OkBS bsP_0_2 := bsP_0_2_d.down
lemma bsP_0_ok : OkBS bsP_0 := all_app (all_app (bsP_0_0_ok) (bsP_0_1_ok)) (bsP_0_2_ok)
lemma bsE_0_0_ok : OkBS bsE_0_0 := bsE_0_0_d.down
lemma bsE_0_1_ok : OkBS bsE_0_1 := bsE_0_1_d.down
lemma bsE_0_ok : OkBS bsE_0 := all_app (bsE_0_0_ok) (bsE_0_1_ok)
lemma bsP_2_0_ok : OkBS bsP_2_0 := bsP_2_0_d.down
lemma bsP_2_1_ok : OkBS bsP_2_1 := bsP_2_1_d.down
lemma bsP_2_2_ok : OkBS bsP_2_2 := bsP_2_2_d.down
lemma bsP_2_3_ok : OkBS bsP_2_3 := bsP_2_3_d.down
lemma bsP_2_4_ok : OkBS bsP_2_4 := bsP_2_4_d.down
lemma bsP_2_ok : OkBS bsP_2 := all_app (all_app (all_app (all_app (bsP_2_0_ok) (bsP_2_1_ok)) (bsP_2_2_ok)) (bsP_2_3_ok)) (bsP_2_4_ok)
lemma bsE_2_0_ok : OkBS bsE_2_0 := bsE_2_0_d.down
lemma bsE_2_1_ok : OkBS bsE_2_1 := bsE_2_1_d.down
lemma bsE_2_ok : OkBS bsE_2 := all_app (bsE_2_0_ok) (bsE_2_1_ok)
lemma bsP_5_0_ok : OkBS bsP_5_0 := bsP_5_0_d.down
lemma bsP_5_1_ok : OkBS bsP_5_1 := bsP_5_1_d.down
lemma bsP_5_2_ok : OkBS bsP_5_2 := bsP_5_2_d.down
lemma bsP_5_ok : OkBS bsP_5 := all_app (all_app (bsP_5_0_ok) (bsP_5_1_ok)) (bsP_5_2_ok)
lemma bsE_5_0_ok : OkBS bsE_5_0 := bsE_5_0_d.down
lemma bsE_5_1_ok : OkBS bsE_5_1 := bsE_5_1_d.down
lemma bsE_5_ok : OkBS bsE_5 := all_app (bsE_5_0_ok) (bsE_5_1_ok)
lemma bsP_7_0_ok : OkBS bsP_7_0 := bsP_7_0_d.down
lemma bsP_7_1_ok : OkBS bsP_7_1 := bsP_7_1_d.down
lemma bsP_7_2_ok : OkBS bsP_7_2 := bsP_7_2_d.down
lemma bsP_7_ok : OkBS bsP_7 := all_app (all_app (bsP_7_0_ok) (bsP_7_1_ok)) (bsP_7_2_ok)
lemma bsE_7_0_ok : OkBS bsE_7_0 := bsE_7_0_d.down
lemma bsE_7_1_ok : OkBS bsE_7_1 := bsE_7_1_d.down
lemma bsE_7_2_ok : OkBS bsE_7_2 := bsE_7_2_d.down
lemma bsE_7_ok : OkBS bsE_7 := all_app (all_app (bsE_7_0_ok) (bsE_7_1_ok)) (bsE_7_2_ok)
lemma bsP_9_0_ok : OkBS bsP_9_0 := bsP_9_0_d.down
lemma bsP_9_1_ok : OkBS bsP_9_1 := bsP_9_1_d.down
lemma bsP_9_2_ok : OkBS bsP_9_2 := bsP_9_2_d.down
lemma bsP_9_3_ok : OkBS bsP_9_3 := bsP_9_3_d.down
lemma bsP_9_ok : OkBS bsP_9 := all_app (all_app (all_app (bsP_9_0_ok) (bsP_9_1_ok)) (bsP_9_2_ok)) (bsP_9_3_ok)
lemma bsE_9_0_ok : OkBS bsE_9_0 := bsE_9_0_d.down
lemma bsE_9_1_ok : OkBS bsE_9_1 := bsE_9_1_d.down
lemma bsE_9_2_ok : OkBS bsE_9_2 := bsE_9_2_d.down
lemma bsE_9_ok : OkBS bsE_9 := all_app (all_app (bsE_9_0_ok) (bsE_9_1_ok)) (bsE_9_2_ok)
lemma bsP_11_0_ok : OkBS bsP_11_0 := bsP_11_0_d.down
lemma bsP_11_1_ok : OkBS bsP_11_1 := bsP_11_1_d.down
lemma bsP_11_2_ok : OkBS bsP_11_2 := bsP_11_2_d.down
lemma bsP_11_ok : OkBS bsP_11 := all_app (all_app (bsP_11_0_ok) (bsP_11_1_ok)) (bsP_11_2_ok)
lemma bsE_11_0_ok : OkBS bsE_11_0 := bsE_11_0_d.down
lemma bsE_11_1_ok : OkBS bsE_11_1 := bsE_11_1_d.down
lemma bsE_11_ok : OkBS bsE_11 := all_app (bsE_11_0_ok) (bsE_11_1_ok)
lemma lowChains_ok : lowChainsB = true := lowChains_d.down
lemma upChains_c1_ok : upChainsC1B = true := upChains_c1_d.down
lemma upChains_c2_ok : upChainsC2B = true := upChains_c2_d.down
lemma bsH0_ok : bsH0.all checkBandSpecFull = true := bsH0_d.down
lemma regAH0Inf_ok : checkRegAH0Inf bsH0Tree = true := regAH0Inf_d.down
lemma finTU_0_0_ok : OkTU finTU_0_0 := finTU_0_0_d.down
lemma finTU_0_1_ok : OkTU finTU_0_1 := finTU_0_1_d.down
lemma finTU_0_2_ok : OkTU finTU_0_2 := finTU_0_2_d.down
lemma finTU_0_3_ok : OkTU finTU_0_3 := finTU_0_3_d.down
lemma finTU_0_4_ok : OkTU finTU_0_4 := finTU_0_4_d.down
lemma finTU_0_5_ok : OkTU finTU_0_5 := finTU_0_5_d.down
lemma finTU_0_6_ok : OkTU finTU_0_6 := finTU_0_6_d.down
lemma finTU_0_7_ok : OkTU finTU_0_7 := finTU_0_7_d.down
lemma finTUM_0_ok : OkTU finTUM_0 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_0_0_ok) (finTU_0_1_ok)) (finTU_0_2_ok)) (finTU_0_3_ok)) (finTU_0_4_ok)) (finTU_0_5_ok)) (finTU_0_6_ok)) (finTU_0_7_ok)
lemma sps0D_0_0_ok : Ok0D sps0D_0_0 := sps0D_0_0_d.down
lemma sps0D_0_1_ok : Ok0D sps0D_0_1 := sps0D_0_1_d.down
lemma sps0D_0_2_ok : Ok0D sps0D_0_2 := sps0D_0_2_d.down
lemma sps0D_0_3_ok : Ok0D sps0D_0_3 := sps0D_0_3_d.down
lemma sps0D_0_4_ok : Ok0D sps0D_0_4 := sps0D_0_4_d.down
lemma sps0DM_0_ok : Ok0D sps0DM_0 := all_app (all_app (all_app (all_app (sps0D_0_0_ok) (sps0D_0_1_ok)) (sps0D_0_2_ok)) (sps0D_0_3_ok)) (sps0D_0_4_ok)
lemma finRem_0_0_ok : checkRemRowsFast 0 0 40 bsRem_0 sps0DM_0 finTUM_0 = true := finRem_0_0_d.down
lemma finRem_0_1_ok : checkRemRowsFast 0 40 38 bsRem_0 [] [] = true := finRem_0_1_d.down
lemma finTU_2_0_ok : OkTU finTU_2_0 := finTU_2_0_d.down
lemma finTU_2_1_ok : OkTU finTU_2_1 := finTU_2_1_d.down
lemma finTU_2_2_ok : OkTU finTU_2_2 := finTU_2_2_d.down
lemma finTU_2_3_ok : OkTU finTU_2_3 := finTU_2_3_d.down
lemma finTU_2_4_ok : OkTU finTU_2_4 := finTU_2_4_d.down
lemma finTU_2_5_ok : OkTU finTU_2_5 := finTU_2_5_d.down
lemma finTU_2_6_ok : OkTU finTU_2_6 := finTU_2_6_d.down
lemma finTU_2_7_ok : OkTU finTU_2_7 := finTU_2_7_d.down
lemma finTU_2_8_ok : OkTU finTU_2_8 := finTU_2_8_d.down
lemma finTU_2_9_ok : OkTU finTU_2_9 := finTU_2_9_d.down
lemma finTU_2_10_ok : OkTU finTU_2_10 := finTU_2_10_d.down
lemma finTU_2_11_ok : OkTU finTU_2_11 := finTU_2_11_d.down
lemma finTU_2_12_ok : OkTU finTU_2_12 := finTU_2_12_d.down
lemma finTU_2_13_ok : OkTU finTU_2_13 := finTU_2_13_d.down
lemma finTU_2_14_ok : OkTU finTU_2_14 := finTU_2_14_d.down
lemma finTU_2_15_ok : OkTU finTU_2_15 := finTU_2_15_d.down
lemma finTU_2_16_ok : OkTU finTU_2_16 := finTU_2_16_d.down
lemma finTU_2_17_ok : OkTU finTU_2_17 := finTU_2_17_d.down
lemma finTU_2_18_ok : OkTU finTU_2_18 := finTU_2_18_d.down
lemma finTU_2_19_ok : OkTU finTU_2_19 := finTU_2_19_d.down
lemma finTU_2_20_ok : OkTU finTU_2_20 := finTU_2_20_d.down
lemma finTU_2_21_ok : OkTU finTU_2_21 := finTU_2_21_d.down
lemma finTU_2_22_ok : OkTU finTU_2_22 := finTU_2_22_d.down
lemma finTU_2_23_ok : OkTU finTU_2_23 := finTU_2_23_d.down
lemma finTU_2_24_ok : OkTU finTU_2_24 := finTU_2_24_d.down
lemma finTU_2_25_ok : OkTU finTU_2_25 := finTU_2_25_d.down
lemma finTU_2_26_ok : OkTU finTU_2_26 := finTU_2_26_d.down
lemma finTU_2_27_ok : OkTU finTU_2_27 := finTU_2_27_d.down
lemma finTU_2_28_ok : OkTU finTU_2_28 := finTU_2_28_d.down
lemma finTU_2_29_ok : OkTU finTU_2_29 := finTU_2_29_d.down
lemma finTUM_2_ok : OkTU finTUM_2 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_2_0_ok) (finTU_2_1_ok)) (finTU_2_2_ok)) (finTU_2_3_ok)) (finTU_2_4_ok)) (finTU_2_5_ok)) (finTU_2_6_ok)) (finTU_2_7_ok)) (finTU_2_8_ok)) (finTU_2_9_ok)) (finTU_2_10_ok)) (finTU_2_11_ok)) (finTU_2_12_ok)) (finTU_2_13_ok)) (finTU_2_14_ok)) (finTU_2_15_ok)) (finTU_2_16_ok)) (finTU_2_17_ok)) (finTU_2_18_ok)) (finTU_2_19_ok)) (finTU_2_20_ok)) (finTU_2_21_ok)) (finTU_2_22_ok)) (finTU_2_23_ok)) (finTU_2_24_ok)) (finTU_2_25_ok)) (finTU_2_26_ok)) (finTU_2_27_ok)) (finTU_2_28_ok)) (finTU_2_29_ok)
lemma sps0D_2_0_ok : Ok0D sps0D_2_0 := sps0D_2_0_d.down
lemma sps0D_2_1_ok : Ok0D sps0D_2_1 := sps0D_2_1_d.down
lemma sps0D_2_2_ok : Ok0D sps0D_2_2 := sps0D_2_2_d.down
lemma sps0D_2_3_ok : Ok0D sps0D_2_3 := sps0D_2_3_d.down
lemma sps0D_2_4_ok : Ok0D sps0D_2_4 := sps0D_2_4_d.down
lemma sps0D_2_5_ok : Ok0D sps0D_2_5 := sps0D_2_5_d.down
lemma sps0D_2_6_ok : Ok0D sps0D_2_6 := sps0D_2_6_d.down
lemma sps0D_2_7_ok : Ok0D sps0D_2_7 := sps0D_2_7_d.down
lemma sps0D_2_8_ok : Ok0D sps0D_2_8 := sps0D_2_8_d.down
lemma sps0D_2_9_ok : Ok0D sps0D_2_9 := sps0D_2_9_d.down
lemma sps0D_2_10_ok : Ok0D sps0D_2_10 := sps0D_2_10_d.down
lemma sps0D_2_11_ok : Ok0D sps0D_2_11 := sps0D_2_11_d.down
lemma sps0D_2_12_ok : Ok0D sps0D_2_12 := sps0D_2_12_d.down
lemma sps0DM_2_ok : Ok0D sps0DM_2 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_2_0_ok) (sps0D_2_1_ok)) (sps0D_2_2_ok)) (sps0D_2_3_ok)) (sps0D_2_4_ok)) (sps0D_2_5_ok)) (sps0D_2_6_ok)) (sps0D_2_7_ok)) (sps0D_2_8_ok)) (sps0D_2_9_ok)) (sps0D_2_10_ok)) (sps0D_2_11_ok)) (sps0D_2_12_ok)
lemma finRem_2_0_ok : checkRemRowsFast 2 0 40 bsRem_2 sps0DM_2 finTUM_2 = true := finRem_2_0_d.down
lemma finRem_2_1_ok : checkRemRowsFast 2 40 38 bsRem_2 [] [] = true := finRem_2_1_d.down
lemma finTU_5_0_ok : OkTU finTU_5_0 := finTU_5_0_d.down
lemma finTU_5_1_ok : OkTU finTU_5_1 := finTU_5_1_d.down
lemma finTU_5_2_ok : OkTU finTU_5_2 := finTU_5_2_d.down
lemma finTU_5_3_ok : OkTU finTU_5_3 := finTU_5_3_d.down
lemma finTU_5_4_ok : OkTU finTU_5_4 := finTU_5_4_d.down
lemma finTU_5_5_ok : OkTU finTU_5_5 := finTU_5_5_d.down
lemma finTU_5_6_ok : OkTU finTU_5_6 := finTU_5_6_d.down
lemma finTU_5_7_ok : OkTU finTU_5_7 := finTU_5_7_d.down
lemma finTU_5_8_ok : OkTU finTU_5_8 := finTU_5_8_d.down
lemma finTU_5_9_ok : OkTU finTU_5_9 := finTU_5_9_d.down
lemma finTU_5_10_ok : OkTU finTU_5_10 := finTU_5_10_d.down
lemma finTU_5_11_ok : OkTU finTU_5_11 := finTU_5_11_d.down
lemma finTU_5_12_ok : OkTU finTU_5_12 := finTU_5_12_d.down
lemma finTU_5_13_ok : OkTU finTU_5_13 := finTU_5_13_d.down
lemma finTU_5_14_ok : OkTU finTU_5_14 := finTU_5_14_d.down
lemma finTU_5_15_ok : OkTU finTU_5_15 := finTU_5_15_d.down
lemma finTU_5_16_ok : OkTU finTU_5_16 := finTU_5_16_d.down
lemma finTU_5_17_ok : OkTU finTU_5_17 := finTU_5_17_d.down
lemma finTU_5_18_ok : OkTU finTU_5_18 := finTU_5_18_d.down
lemma finTU_5_19_ok : OkTU finTU_5_19 := finTU_5_19_d.down
lemma finTU_5_20_ok : OkTU finTU_5_20 := finTU_5_20_d.down
lemma finTU_5_21_ok : OkTU finTU_5_21 := finTU_5_21_d.down
lemma finTU_5_22_ok : OkTU finTU_5_22 := finTU_5_22_d.down
lemma finTU_5_23_ok : OkTU finTU_5_23 := finTU_5_23_d.down
lemma finTUM_5_ok : OkTU finTUM_5 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_5_0_ok) (finTU_5_1_ok)) (finTU_5_2_ok)) (finTU_5_3_ok)) (finTU_5_4_ok)) (finTU_5_5_ok)) (finTU_5_6_ok)) (finTU_5_7_ok)) (finTU_5_8_ok)) (finTU_5_9_ok)) (finTU_5_10_ok)) (finTU_5_11_ok)) (finTU_5_12_ok)) (finTU_5_13_ok)) (finTU_5_14_ok)) (finTU_5_15_ok)) (finTU_5_16_ok)) (finTU_5_17_ok)) (finTU_5_18_ok)) (finTU_5_19_ok)) (finTU_5_20_ok)) (finTU_5_21_ok)) (finTU_5_22_ok)) (finTU_5_23_ok)
lemma sps0D_5_0_ok : Ok0D sps0D_5_0 := sps0D_5_0_d.down
lemma sps0D_5_1_ok : Ok0D sps0D_5_1 := sps0D_5_1_d.down
lemma sps0D_5_2_ok : Ok0D sps0D_5_2 := sps0D_5_2_d.down
lemma sps0D_5_3_ok : Ok0D sps0D_5_3 := sps0D_5_3_d.down
lemma sps0D_5_4_ok : Ok0D sps0D_5_4 := sps0D_5_4_d.down
lemma sps0D_5_5_ok : Ok0D sps0D_5_5 := sps0D_5_5_d.down
lemma sps0D_5_6_ok : Ok0D sps0D_5_6 := sps0D_5_6_d.down
lemma sps0D_5_7_ok : Ok0D sps0D_5_7 := sps0D_5_7_d.down
lemma sps0D_5_8_ok : Ok0D sps0D_5_8 := sps0D_5_8_d.down
lemma sps0D_5_9_ok : Ok0D sps0D_5_9 := sps0D_5_9_d.down
lemma sps0D_5_10_ok : Ok0D sps0D_5_10 := sps0D_5_10_d.down
lemma sps0DM_5_ok : Ok0D sps0DM_5 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_5_0_ok) (sps0D_5_1_ok)) (sps0D_5_2_ok)) (sps0D_5_3_ok)) (sps0D_5_4_ok)) (sps0D_5_5_ok)) (sps0D_5_6_ok)) (sps0D_5_7_ok)) (sps0D_5_8_ok)) (sps0D_5_9_ok)) (sps0D_5_10_ok)
lemma finRem_5_0_ok : checkRemRowsFast 5 0 40 bsRem_5 sps0DM_5 finTUM_5 = true := finRem_5_0_d.down
lemma finRem_5_1_ok : checkRemRowsFast 5 40 38 bsRem_5 [] [] = true := finRem_5_1_d.down
lemma finTU_7_0_ok : OkTU finTU_7_0 := finTU_7_0_d.down
lemma finTU_7_1_ok : OkTU finTU_7_1 := finTU_7_1_d.down
lemma finTU_7_2_ok : OkTU finTU_7_2 := finTU_7_2_d.down
lemma finTU_7_3_ok : OkTU finTU_7_3 := finTU_7_3_d.down
lemma finTU_7_4_ok : OkTU finTU_7_4 := finTU_7_4_d.down
lemma finTU_7_5_ok : OkTU finTU_7_5 := finTU_7_5_d.down
lemma finTU_7_6_ok : OkTU finTU_7_6 := finTU_7_6_d.down
lemma finTU_7_7_ok : OkTU finTU_7_7 := finTU_7_7_d.down
lemma finTU_7_8_ok : OkTU finTU_7_8 := finTU_7_8_d.down
lemma finTU_7_9_ok : OkTU finTU_7_9 := finTU_7_9_d.down
lemma finTU_7_10_ok : OkTU finTU_7_10 := finTU_7_10_d.down
lemma finTU_7_11_ok : OkTU finTU_7_11 := finTU_7_11_d.down
lemma finTU_7_12_ok : OkTU finTU_7_12 := finTU_7_12_d.down
lemma finTU_7_13_ok : OkTU finTU_7_13 := finTU_7_13_d.down
lemma finTU_7_14_ok : OkTU finTU_7_14 := finTU_7_14_d.down
lemma finTU_7_15_ok : OkTU finTU_7_15 := finTU_7_15_d.down
lemma finTU_7_16_ok : OkTU finTU_7_16 := finTU_7_16_d.down
lemma finTU_7_17_ok : OkTU finTU_7_17 := finTU_7_17_d.down
lemma finTU_7_18_ok : OkTU finTU_7_18 := finTU_7_18_d.down
lemma finTU_7_19_ok : OkTU finTU_7_19 := finTU_7_19_d.down
lemma finTUM_7_ok : OkTU finTUM_7 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_7_0_ok) (finTU_7_1_ok)) (finTU_7_2_ok)) (finTU_7_3_ok)) (finTU_7_4_ok)) (finTU_7_5_ok)) (finTU_7_6_ok)) (finTU_7_7_ok)) (finTU_7_8_ok)) (finTU_7_9_ok)) (finTU_7_10_ok)) (finTU_7_11_ok)) (finTU_7_12_ok)) (finTU_7_13_ok)) (finTU_7_14_ok)) (finTU_7_15_ok)) (finTU_7_16_ok)) (finTU_7_17_ok)) (finTU_7_18_ok)) (finTU_7_19_ok)
lemma sps0D_7_0_ok : Ok0D sps0D_7_0 := sps0D_7_0_d.down
lemma sps0D_7_1_ok : Ok0D sps0D_7_1 := sps0D_7_1_d.down
lemma sps0D_7_2_ok : Ok0D sps0D_7_2 := sps0D_7_2_d.down
lemma sps0D_7_3_ok : Ok0D sps0D_7_3 := sps0D_7_3_d.down
lemma sps0D_7_4_ok : Ok0D sps0D_7_4 := sps0D_7_4_d.down
lemma sps0D_7_5_ok : Ok0D sps0D_7_5 := sps0D_7_5_d.down
lemma sps0D_7_6_ok : Ok0D sps0D_7_6 := sps0D_7_6_d.down
lemma sps0D_7_7_ok : Ok0D sps0D_7_7 := sps0D_7_7_d.down
lemma sps0D_7_8_ok : Ok0D sps0D_7_8 := sps0D_7_8_d.down
lemma sps0DM_7_ok : Ok0D sps0DM_7 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_7_0_ok) (sps0D_7_1_ok)) (sps0D_7_2_ok)) (sps0D_7_3_ok)) (sps0D_7_4_ok)) (sps0D_7_5_ok)) (sps0D_7_6_ok)) (sps0D_7_7_ok)) (sps0D_7_8_ok)
lemma finRem_7_0_ok : checkRemRowsFast 7 0 40 bsRem_7 sps0DM_7 finTUM_7 = true := finRem_7_0_d.down
lemma finRem_7_1_ok : checkRemRowsFast 7 40 38 bsRem_7 [] [] = true := finRem_7_1_d.down
lemma finTU_9_0_ok : OkTU finTU_9_0 := finTU_9_0_d.down
lemma finTU_9_1_ok : OkTU finTU_9_1 := finTU_9_1_d.down
lemma finTU_9_2_ok : OkTU finTU_9_2 := finTU_9_2_d.down
lemma finTU_9_3_ok : OkTU finTU_9_3 := finTU_9_3_d.down
lemma finTU_9_4_ok : OkTU finTU_9_4 := finTU_9_4_d.down
lemma finTU_9_5_ok : OkTU finTU_9_5 := finTU_9_5_d.down
lemma finTU_9_6_ok : OkTU finTU_9_6 := finTU_9_6_d.down
lemma finTU_9_7_ok : OkTU finTU_9_7 := finTU_9_7_d.down
lemma finTU_9_8_ok : OkTU finTU_9_8 := finTU_9_8_d.down
lemma finTU_9_9_ok : OkTU finTU_9_9 := finTU_9_9_d.down
lemma finTU_9_10_ok : OkTU finTU_9_10 := finTU_9_10_d.down
lemma finTU_9_11_ok : OkTU finTU_9_11 := finTU_9_11_d.down
lemma finTU_9_12_ok : OkTU finTU_9_12 := finTU_9_12_d.down
lemma finTU_9_13_ok : OkTU finTU_9_13 := finTU_9_13_d.down
lemma finTU_9_14_ok : OkTU finTU_9_14 := finTU_9_14_d.down
lemma finTU_9_15_ok : OkTU finTU_9_15 := finTU_9_15_d.down
lemma finTUM_9_ok : OkTU finTUM_9 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_9_0_ok) (finTU_9_1_ok)) (finTU_9_2_ok)) (finTU_9_3_ok)) (finTU_9_4_ok)) (finTU_9_5_ok)) (finTU_9_6_ok)) (finTU_9_7_ok)) (finTU_9_8_ok)) (finTU_9_9_ok)) (finTU_9_10_ok)) (finTU_9_11_ok)) (finTU_9_12_ok)) (finTU_9_13_ok)) (finTU_9_14_ok)) (finTU_9_15_ok)
lemma sps0D_9_0_ok : Ok0D sps0D_9_0 := sps0D_9_0_d.down
lemma sps0D_9_1_ok : Ok0D sps0D_9_1 := sps0D_9_1_d.down
lemma sps0D_9_2_ok : Ok0D sps0D_9_2 := sps0D_9_2_d.down
lemma sps0D_9_3_ok : Ok0D sps0D_9_3 := sps0D_9_3_d.down
lemma sps0D_9_4_ok : Ok0D sps0D_9_4 := sps0D_9_4_d.down
lemma sps0D_9_5_ok : Ok0D sps0D_9_5 := sps0D_9_5_d.down
lemma sps0D_9_6_ok : Ok0D sps0D_9_6 := sps0D_9_6_d.down
lemma sps0D_9_7_ok : Ok0D sps0D_9_7 := sps0D_9_7_d.down
lemma sps0D_9_8_ok : Ok0D sps0D_9_8 := sps0D_9_8_d.down
lemma sps0D_9_9_ok : Ok0D sps0D_9_9 := sps0D_9_9_d.down
lemma sps0D_9_10_ok : Ok0D sps0D_9_10 := sps0D_9_10_d.down
lemma sps0D_9_11_ok : Ok0D sps0D_9_11 := sps0D_9_11_d.down
lemma sps0D_9_12_ok : Ok0D sps0D_9_12 := sps0D_9_12_d.down
lemma sps0D_9_13_ok : Ok0D sps0D_9_13 := sps0D_9_13_d.down
lemma sps0D_9_14_ok : Ok0D sps0D_9_14 := sps0D_9_14_d.down
lemma sps0D_9_15_ok : Ok0D sps0D_9_15 := sps0D_9_15_d.down
lemma sps0D_9_16_ok : Ok0D sps0D_9_16 := sps0D_9_16_d.down
lemma sps0D_9_17_ok : Ok0D sps0D_9_17 := sps0D_9_17_d.down
lemma sps0D_9_18_ok : Ok0D sps0D_9_18 := sps0D_9_18_d.down
lemma sps0D_9_19_ok : Ok0D sps0D_9_19 := sps0D_9_19_d.down
lemma sps0DM_9_ok : Ok0D sps0DM_9 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_9_0_ok) (sps0D_9_1_ok)) (sps0D_9_2_ok)) (sps0D_9_3_ok)) (sps0D_9_4_ok)) (sps0D_9_5_ok)) (sps0D_9_6_ok)) (sps0D_9_7_ok)) (sps0D_9_8_ok)) (sps0D_9_9_ok)) (sps0D_9_10_ok)) (sps0D_9_11_ok)) (sps0D_9_12_ok)) (sps0D_9_13_ok)) (sps0D_9_14_ok)) (sps0D_9_15_ok)) (sps0D_9_16_ok)) (sps0D_9_17_ok)) (sps0D_9_18_ok)) (sps0D_9_19_ok)
lemma finRem_9_0_ok : checkRemRowsFast 9 0 40 bsRem_9 sps0DM_9 finTUM_9 = true := finRem_9_0_d.down
lemma finRem_9_1_ok : checkRemRowsFast 9 40 38 bsRem_9 [] [] = true := finRem_9_1_d.down
lemma finTU_11_0_ok : OkTU finTU_11_0 := finTU_11_0_d.down
lemma finTU_11_1_ok : OkTU finTU_11_1 := finTU_11_1_d.down
lemma finTU_11_2_ok : OkTU finTU_11_2 := finTU_11_2_d.down
lemma finTU_11_3_ok : OkTU finTU_11_3 := finTU_11_3_d.down
lemma finTU_11_4_ok : OkTU finTU_11_4 := finTU_11_4_d.down
lemma finTU_11_5_ok : OkTU finTU_11_5 := finTU_11_5_d.down
lemma finTU_11_6_ok : OkTU finTU_11_6 := finTU_11_6_d.down
lemma finTU_11_7_ok : OkTU finTU_11_7 := finTU_11_7_d.down
lemma finTU_11_8_ok : OkTU finTU_11_8 := finTU_11_8_d.down
lemma finTU_11_9_ok : OkTU finTU_11_9 := finTU_11_9_d.down
lemma finTU_11_10_ok : OkTU finTU_11_10 := finTU_11_10_d.down
lemma finTU_11_11_ok : OkTU finTU_11_11 := finTU_11_11_d.down
lemma finTU_11_12_ok : OkTU finTU_11_12 := finTU_11_12_d.down
lemma finTUM_11_ok : OkTU finTUM_11 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_11_0_ok) (finTU_11_1_ok)) (finTU_11_2_ok)) (finTU_11_3_ok)) (finTU_11_4_ok)) (finTU_11_5_ok)) (finTU_11_6_ok)) (finTU_11_7_ok)) (finTU_11_8_ok)) (finTU_11_9_ok)) (finTU_11_10_ok)) (finTU_11_11_ok)) (finTU_11_12_ok)
lemma sps0D_11_0_ok : Ok0D sps0D_11_0 := sps0D_11_0_d.down
lemma sps0D_11_1_ok : Ok0D sps0D_11_1 := sps0D_11_1_d.down
lemma sps0D_11_2_ok : Ok0D sps0D_11_2 := sps0D_11_2_d.down
lemma sps0D_11_3_ok : Ok0D sps0D_11_3 := sps0D_11_3_d.down
lemma sps0D_11_4_ok : Ok0D sps0D_11_4 := sps0D_11_4_d.down
lemma sps0D_11_5_ok : Ok0D sps0D_11_5 := sps0D_11_5_d.down
lemma sps0DM_11_ok : Ok0D sps0DM_11 := all_app (all_app (all_app (all_app (all_app (sps0D_11_0_ok) (sps0D_11_1_ok)) (sps0D_11_2_ok)) (sps0D_11_3_ok)) (sps0D_11_4_ok)) (sps0D_11_5_ok)
lemma finRem_11_0_ok : checkRemRowsFast 11 0 40 bsRem_11 sps0DM_11 finTUM_11 = true := finRem_11_0_d.down
lemma finRem_11_1_ok : checkRemRowsFast 11 40 38 bsRem_11 [] [] = true := finRem_11_1_d.down
lemma bsRem_0_ok : OkBS bsRem_0 := all_app (all_app bsH0_ok bsP_0_ok) bsE_0_ok
lemma bsRem_2_ok : OkBS bsRem_2 := all_app (all_app bsH0_ok bsP_2_ok) bsE_2_ok
lemma bsRem_5_ok : OkBS bsRem_5 := all_app (all_app bsH0_ok bsP_5_ok) bsE_5_ok
lemma bsRem_7_ok : OkBS bsRem_7 := all_app (all_app bsH0_ok bsP_7_ok) bsE_7_ok
lemma bsRem_9_ok : OkBS bsRem_9 := all_app (all_app bsH0_ok bsP_9_ok) bsE_9_ok
lemma bsRem_11_ok : OkBS bsRem_11 := all_app (all_app bsH0_ok bsP_11_ok) bsE_11_ok
lemma allBSTree_ok : allBSTree.all checkBandSpecFull = true := BTree.all_ofList (all_app (all_app (all_app (all_app (all_app (bsP_0_ok) (bsP_2_ok)) (bsP_5_ok)) (bsP_7_ok)) (bsP_9_ok)) (bsP_11_ok))

lemma solve_large_r (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ}
    (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) (hr : 936 ≤ odd5.length)
    (hNotRC : ¬ InRC24 (c == 1) t3 odd5.length)
    (hNotSW : ¬ (c = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem : odd5.length % 12 = 0 ∨ odd5.length % 12 = 2 ∨ odd5.length % 12 = 5 ∨ odd5.length % 12 = 7 ∨ odd5.length % 12 = 9 ∨ odd5.length % 12 = 11) : CoreGoal c t3 odd5 := by
  have hlt36 : t3 < odd5.length + 36 := by
    by_contra hge
    have hbd := rc24PairTbl_bounds (c == 1) ((t3 + odd5.length) % 12)
    exact hNotRC ⟨by omega, by omega⟩
  by_cases hc10 : c = 1 ∧ t3 = 0
  · rcases hc10 with ⟨rfl, rfl⟩; exact solve_c1_t3_0_large hbase_4 hC1 hC2 (BTree.all_ofList bsH0_ok) regAH0Inf_ok hodd hr
  · by_cases hc11 : c = 1 ∧ t3 = 1
    · exact absurd ⟨hc11.1, hc11.2, by omega, by omega, by omega⟩ hNotSW
    · let k24 := odd5.length / 24; let r24 := odd5.length % 24
      have hk39 : 39 ≤ k24 := by omega
      have hr_eq : odd5.length = 24 * k24 + r24 := by omega
      have hslot : ∃ s, s < 12 ∧ r24At s = r24 := by
        have hr24_cases : r24 = 0 ∨ r24 = 12 ∨ r24 = 2 ∨ r24 = 14 ∨ r24 = 5 ∨ r24 = 17 ∨ r24 = 7 ∨ r24 = 19 ∨ r24 = 9 ∨ r24 = 21 ∨ r24 = 11 ∨ r24 = 23 := by omega
        rcases hr24_cases with h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24
        · exact ⟨0, by decide, h24.symm⟩
        · exact ⟨1, by decide, h24.symm⟩
        · exact ⟨2, by decide, h24.symm⟩
        · exact ⟨3, by decide, h24.symm⟩
        · exact ⟨4, by decide, h24.symm⟩
        · exact ⟨5, by decide, h24.symm⟩
        · exact ⟨6, by decide, h24.symm⟩
        · exact ⟨7, by decide, h24.symm⟩
        · exact ⟨8, by decide, h24.symm⟩
        · exact ⟨9, by decide, h24.symm⟩
        · exact ⟨10, by decide, h24.symm⟩
        · exact ⟨11, by decide, h24.symm⟩
      rcases hslot with ⟨s, hs12, hrs⟩
      by_cases hlow : t3 ≤ 15 * k24
      · have hlo2 : c = 1 → 2 ≤ t3 := fun hc1 => by omega
        have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp lowChains_ok (c - 1) (List.mem_range.mpr (by omega))) s (List.mem_range.mpr hs12)) (t3 % 6) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        rw [show c - 1 + 1 = c by omega, hrs] at hok
        cases hget : lowChainTree.get? ((c - 1) * 72 + s * 6 + t3 % 6) with
        | none => rw [hget] at hok; cases hok
        | some lks => rw [hget] at hok; exact checkLowChain_sound hbase_4 hC1 hC2 allBSTree_ok hc hok hk39 rfl hlo2 hlow hodd hr_eq
      · have hum24_lt : (t3 - 2 * k24) % 24 < 24 := Nat.mod_lt _ (by omega)
        rcases hc with rfl | rfl
        · have hok := List.all_eq_true.mp (List.all_eq_true.mp upChains_c1_ok s (List.mem_range.mpr hs12)) ((t3 - 2 * k24) % 24) (List.mem_range.mpr hum24_lt)
          rw [hrs] at hok
          cases hget : upChainTree.get? (s * 24 + (t3 - 2 * k24) % 24) with
          | none => rw [hget] at hok; cases hok
          | some lks => rw [hget] at hok; exact checkUpChain_sound hbase_4 hC1 hC2 allBSTree_ok (Or.inl rfl) hok hk39 (by omega) (by omega) rfl hodd hr_eq
        · have hok := List.all_eq_true.mp (List.all_eq_true.mp upChains_c2_ok s (List.mem_range.mpr hs12)) ((t3 - 2 * k24) % 24) (List.mem_range.mpr hum24_lt)
          rw [hrs] at hok
          cases hget : upChainTree.get? (288 + s * 24 + (t3 - 2 * k24) % 24) with
          | none => rw [hget] at hok; cases hok
          | some lks => rw [hget] at hok; exact checkUpChain_sound hbase_4 hC1 hC2 allBSTree_ok (Or.inr rfl) hok hk39 (by omega) (by omega) rfl hodd hr_eq

private lemma solve_fin_rem (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {rem : ℕ} {bsList : List BandSpec} {sps0D : List BandSpec0D} {tbls : List FinTableU}
    (hBS : bsList.all checkBandSpecFull = true)
    (h0D : sps0D.all checkBandSpec0D = true) (hTU : tbls.all checkFinTableU = true)
    (hrows0 : checkRemRowsFast rem 0 40 bsList sps0D tbls = true)
    (hrows1 : checkRemRowsFast rem 40 38 bsList [] [] = true)
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hbig : 4 ≤ t3 + odd5.length) (hhi : t3 < max (odd5.length + 36) (74 - odd5.length))
    (hr1 : 1 ≤ odd5.length) (hr935 : odd5.length ≤ 935)
    (hNotRC : ¬ InRC24 (c == 1) t3 odd5.length)
    (hNotSW : ¬ (c = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem : odd5.length % 12 = rem) : CoreGoal c t3 odd5 := by
  let q := if rem = 0 then odd5.length / 12 - 1 else odd5.length / 12
  have hq78 : q < 78 := by dsimp only [q]; split_ifs <;> omega
  have hr_eq : 12 * q + (if rem == 0 then 12 else rem) = odd5.length := by
    dsimp only [q]; by_cases h0 : rem = 0 <;> simp [h0] <;> omega
  by_cases hq40 : q < 40
  · exact checkRemRowsFast_sound hbase_4 hC1 hC2 hBS h0D hTU hrows0 hc hodd hbig hhi hr935 hNotRC hNotSW hq40 (by simpa using hr_eq)
  · exact checkRemRowsFast_sound hbase_4 hC1 hC2 hBS rfl rfl hrows1 hc hodd hbig hhi hr935 hNotRC hNotSW (dq := q - 40) (by omega) (by rw [show 40 + (q - 40) = q by omega]; exact hr_eq)

lemma solve_small_r (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ}
    (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) (hbig : 4 ≤ t3 + odd5.length)
    (hr1 : 1 ≤ odd5.length) (hr935 : odd5.length ≤ 935)
    (hNotRC : ¬ InRC24 (c == 1) t3 odd5.length)
    (hNotSW : ¬ (c = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem : odd5.length % 12 = 0 ∨ odd5.length % 12 = 2 ∨ odd5.length % 12 = 5 ∨ odd5.length % 12 = 7 ∨ odd5.length % 12 = 9 ∨ odd5.length % 12 = 11) : CoreGoal c t3 odd5 := by
  have hhi : t3 < max (odd5.length + 36) (74 - odd5.length) := by
    by_contra hge
    have hbd := rc24PairTbl_bounds (c == 1) ((t3 + odd5.length) % 12)
    exact hNotRC ⟨by omega, by omega⟩
  rcases hrem with h | h | h | h | h | h
  · exact solve_fin_rem hC1 hC2 bsRem_0_ok sps0DM_0_ok finTUM_0_ok finRem_0_0_ok finRem_0_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_2_ok sps0DM_2_ok finTUM_2_ok finRem_2_0_ok finRem_2_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_5_ok sps0DM_5_ok finTUM_5_ok finRem_5_0_ok finRem_5_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_7_ok sps0DM_7_ok finTUM_7_ok finRem_7_0_ok finRem_7_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_9_ok sps0DM_9_ok finTUM_9_ok finRem_9_0_ok finRem_9_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_11_ok sps0DM_11_ok finTUM_11_ok finRem_11_0_ok finRem_11_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h

theorem main_proof : OMA.R_arxiv_1908_11300_R2.H3 := by
  intro hC1g hC2g c4 t3 odd5 hodd hbig hr1 hrem hNotRC hNotSW
  have hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3) := fun n hn => (hasCycleGDL_iff_hasGDL _).mpr (hC1g n hn)
  have hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3) := fun n hn => (hasCycleGDL_iff_hasGDL _).mpr (hC2g n hn)
  rw [← hasCycleGDL_iff_hasGDL]
  cases c4
  · simp only [Bool.false_eq_true, ↓reduceIte] at hNotRC ⊢
    have hNRC : ¬ InRC24 (1 == 1) t3 odd5.length := hNotRC
    have hNSW : ¬ (1 = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32) :=
      fun h => hNotSW ⟨rfl, h.2⟩
    by_cases hr936 : 936 ≤ odd5.length
    · simpa [CoreGoal] using solve_large_r hC1 hC2 (c := 1) (t3 := t3) (Or.inl rfl) hodd hr936 hNRC hNSW hrem
    · simpa [CoreGoal] using solve_small_r hC1 hC2 (c := 1) (t3 := t3) (Or.inl rfl) hodd hbig hr1 (by omega) hNRC hNSW hrem
  · simp only [↓reduceIte] at hNotRC ⊢
    have hNRC : ¬ InRC24 (2 == 1) t3 odd5.length := hNotRC
    have hNSW : ¬ (2 = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32) :=
      fun h => by omega
    by_cases hr936 : 936 ≤ odd5.length
    · simpa [CoreGoal] using solve_large_r hC1 hC2 (c := 2) (t3 := t3) (Or.inr rfl) hodd hr936 hNRC hNSW hrem
    · simpa [CoreGoal] using solve_small_r hC1 hC2 (c := 2) (t3 := t3) (Or.inr rfl) hodd hbig hr1 (by omega) hNRC hNSW hrem

end HertzPicouleau

theorem OMA.solution : OMA.R_arxiv_1908_11300_R2.H3 := HertzPicouleau.main_proof

