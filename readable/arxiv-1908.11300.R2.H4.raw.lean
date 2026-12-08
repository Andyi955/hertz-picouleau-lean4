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

def bsP_1_0 := uBSP 29 0x3700ab22979693893f2533de278668c9df4e660dfbe612a87b3311636cf757ae474ee6ca030947a799991bf35f6b876dd344e69afbe30c7147cd4bfe1325077811c0ad2be40a4d09ae630f47f5c2ab830d42fe34d43f56f644d269f8adeb2a939e380a9beb53b5f38a7b854c3e86f8d5aa9ce167e305d5c3bfc2217c5d5ab9dbf88c82375441a0b606317d6212b92e7885949c96fbda2e561a3269e35b65f385cf1db5ac71e893cacdf2f42a631ca21eb39e73a05034928f68462
def bsP_1_1 := uBSP 29 0x5a77f2f7671df6013e0eac7a01c17701c6a55955c38d55baefb26c78c4702ff83fcfff5be906612674c0e29489faa9639bf4417580784119c42690d332cca58d0757604cc219cf75be81fb1da7e542e073317b10445152052b312f53139215462aed6da3f845ecc8ea080476788a1778281c959a67fe1664c1c6b767892e8c1e41a1fa8ed2013933a8befa15507fcd4861ea772a1f0730005e11ed9df5107d1f0acc1105efb01b21b3449d3079997e07a001ab874fa5ca97b215f
def bsP_1_2 := uBSP 28 0x809d3636df9e9bac8ec42213e80aa65a516a6d4e0465874305f63ce5224c386785831dd49b7aa796ebb2418a8013cdb07b14fc802ff98daf628c31d37551edc8f96339a2f200ae2b9c590e27447e9af5fdb15f9aa27266712042c0b12ede554c597849462c1aee0404b030033006f716786082a1d4babb0a85395dd7bacf8003386c30254d6dee294942cb1f11560203e9c77e234c7d2517d940aad2d18c51a5d50f05ba9f0fd416bcc5d408afcf7bd8c42ed6d9
def bsP_1 := bsP_1_0 ++ bsP_1_1 ++ bsP_1_2
def bsE_1_0 := uBSE 25 0x56666d424db6e436357af5700887c1e20b606905125ad7ec5bf1dab32abdca803522f6a6d2d2e913d5df1350848618b892e29d437df78779787bc216876303a5053b2e9df6ffb966f675d44cecc471c673da0e7736bc1d19460b2bdbc21ae46c8cdb97929a4a4720e6061b273dd89f3a30a7893aeee98880c8fdcd9c0f56a9eca9990435a5ff2c20358180b7d1586eb8f3ac9f38e59e49460a7ca05c2666c2250682514ac9829cdc801b76dbc623ad24cbd3b6f134e06afeacdcd4f09cc8f73fd4f57377bb4313285bc91
def bsE_1_1 := uBSE 24 0xdb2752a64934758b463c1ee3685c484f7889f4878d672ca52ae8b3945144628783ce743a8bf2c61d793e5d3d62f44d02b922d4c2ba3a1edf17399b3008482b7f0a20fd5b859a965cbc97ee8048fa9efca72407d9b15cd47321cb0c8fa06710f089f9181f5c4ae67ca6d0d0047e67a5894bae6332650381748b472a333d4b5b18b58f0d458fb7bc5963d7ac711a8964101498aac708a72e88a8e4ebc310e4a94185be9cfc1e119155aaa63d388252578f25b8ca194e7e2022ac709055c39de6d8f61ec
def bsE_1 := bsE_1_0 ++ bsE_1_1
def bsRem_1 := bsH0 ++ bsP_1 ++ bsE_1
def bsP_3_0 := uBSP 32 0x33822077ccb2fe69bb4a65c5b53fd94249746744b7d4049812b767f541bd3e87da30b4053ec6c8857572924ddcb566f7153b5e89a226b9dc45263d7c19877589a37e21012962fec90bee83e97bac3452ea92bfa7417f1b318216c276b95632b62e5ce49eb67e7c921e095bf4bb58f104e8a6b837e8bee2d5c58e06d26254779a594cb8151da18bdf9eb094966a6e9c4e3e877c3d457de0523537d4900249dd061aa9418371497e9e023b0e2530bcf48661afe791a72043587a71cf4370099a65e67ab59e0c10cc40163bfd452d3a
def bsP_3_1 := uBSP 32 0x21df7f6bd893f1ed98f09e98a94c4dc39fb8f3ae048ab795cd539026c46a36a04a6baac57b4ddd3d24b64bdb9ee35e6c0652b1c5dac48daa67cbddf89f02d2efaa01bb13fe8ad8803d44b7eaee96711218f298c4c8ee8e142d69796df534efac9587ec7a889879783bcf8ede4d512ca93f28ef4fdc9f2a3a22f52e757df1f79fa41b7e0fdc628d2234bf083b27cd65bd764762229fe330f952c2150e7e7d6e7d35ae63aa076d2f2cc751af800843bf03d6a68c30667ce4507c97b725363449b8663e5ced5b90036fbcc1bcbb0357
def bsP_3_2 := uBSP 32 0x20a296dfcdde8c242a1e21dcc6eecff9c5ef60ca1bb4f45f4907a138fcf153f66066573efe5adc924646af970115e6e4d3b08013cc968366f4b51a9b1a6923f4955314cc08c388b1322687f1d466b27651e32fcfa7bfb64ad4793dcbe0e430f14abe168d2fce7324d00d66b0b92afe4d646d69c3910f35db7487a3ead440f9a7b5e4d486d1bddbf19e2312a2eb85d1f9ef42020818b8ea26552ec8368eb08df4203e992ce72e2cd092b222b10d0bdd6ce5d19647a99c067bce4c084d9115a49c35d640cd1766bd356f939cd50d21
def bsP_3_3 := uBSP 32 0x187b764c11b144ddea18563da9428bf279db722db355d0c99490e74e4551ccd26ac999a473c976e8b6b0b1bce0a51e71dde161c58cf651989f58a9994a58136f11b0a8f98a029fcd6877dbe5f2e01bbf1b251844f59e520627fac71589aff6334d8df2e021f19542efd539c115a6aeecebbaf9660ed2092c1d590379d496174ad1280c8eba15b5bcf662b8afc1ee532e6fcb7d3ba4753cea0615bd09ba104eb46ffb19b99806266f5a863c872cab02fdf4bf005a7216ca2f570d864950be7bf29c9fba759310a34fb058392af777
def bsP_3 := bsP_3_0 ++ bsP_3_1 ++ bsP_3_2 ++ bsP_3_3
def bsE_3_0 := uBSE 34 0x17599ff56fdfb48346bf933e25b39f6fc7c2a70274e7f4035ffa053c76ab73cec086f4f7c3a245ba4037e4ee5e03537fdd507af5dcf5151f4d23ae080113371ceafae81db62338a6a6e771b1ab7211040cb7c01e74e3a19612425c83214e9156e3ad4092de566b3acde8f2538f3658866e8967f6783e833b15ede18e3cf60312e05c0bfc32bac9cb7c3ce52b4a345f6e9e2ce2cf8bdf07856655de7d5098b974c212c94af318161ed998c1214c1544a614c1fbc8520858e9de695828d6c8d3c54cea246eac76855e727df3eb4aa6ab7d0914603d8af4b532b39207e2ef73cb3da304d98bb3cdd1cc43537a9449db9c7170ef9e7ee67a9d95561507227ce18a89e0973dbf50d89222a65f8f2272649540acc990ce
def bsE_3_1 := uBSE 34 0x1906380799fc1d0c98908204ec7ffbd47de3297d832216c6c65a6f2d010e92674129790bc193e7983570402c4a2d10d00efac783a6e88c07516b098b4daaafd7695d4ac0cb356d487ad4a243202ccec46429e94cc61b2afb76c42f8e95e5f2df13f795decb14be43f8c1022792ff565ceb118ce0de07ff83144e6264aa6fde6f627ce7919d7e9075377436163a0522338b10fd6e48e2c27f1e33ddc12f747d9d7b79c876799f666d9f8d380e0fd422a7c0b069133aed69e49eaaf056a34b17bf4faf4c87d9ebdff2657d7708adacd74dea8651973bf17d825cfa07919b305af51b120f8d5e6561a595399108b9156f988cbee9c4c85739d9f609bc7f7b42c97f766e4535fe9a7ef5044ffce3fef092c90c0fd6c9
def bsE_3_2 := uBSE 34 0x13c4a2d30e6abb6926ed42862f8035e462156c53917a96eaa3a0ea6d2582333095d2140cbe508cf7b5071e491d129183d6f2ffba0ae07ace58b9ba3e4464f9b1b125a2f09002e0b13a3fd5fced79eb2f90abee79c186f1ef088b04742d04bfc15842ba02e495e75d2de95c175d5dffd18df2235e2d16787d52eeec018b59131d1933140907aededd713b149194398daec52e8370164f5a3c4f3d4b35c2fc6961f452b6f1a61e8374a6c3e0777e6651637f69cca54b1651ae7bce663a7015c80c9a871cc36cd732ada6f7398f3758e33b5e742c0ba9dc00c1714dd08e63e783d65e1f3c50d4b429bad8574630fa5f97767c8b51b321030f4773b371580cfac0dc20ac5505a47314eff4feacac84650cf99d2b737f
def bsE_3_3 := uBSE 33 0xf86d2da422604865bc299c8603b1c7568dadbc6ff6d9b51ab2a178b68782cc112be6b27b6147884cf13ff1f23806e98e0ab7ccbb7adee808af7e569152225a2c2a0534407505cc579e96d1cb9d487e00259259841f313717a2b4ef7622e0d55ee8f54c74be78f3ec7a5289f8ef7b090b2f234528a2134d87e996f1ae53a2f53f2f4bac6df7f5f311a33dd91f971fb0305f7bc00551351f70389106b7a24d70f187ba5e3b926c4df4d65f8c279b6821f614dbb319e3d8747e9b3f02369a615fa179d198e59ca8f757cea1d0a96dc2765b1deb5a5019d76e4d2c741569e0e67ec8d035fa357ad2cd2fe0f9fadbb7e8e7c5c3714f633a664fc1edab1eb94078706e1449ad7086aa9c9a7fd9867
def bsE_3 := bsE_3_0 ++ bsE_3_1 ++ bsE_3_2 ++ bsE_3_3
def bsRem_3 := bsH0 ++ bsP_3 ++ bsE_3
def bsP_4_0 := uBSP 29 0x3700ab2104eaec517f00e40bc12480f260281eb2d2e75ae7824c1487ec5d928d5a4f3b4e2719b4e3df5c79a783da835866d0fd25a33c4087ca2d3e1f3935370b03fab2760c3c5d9377aaab53044642150c316b2b2e6879fecfc31856ec42db950353a958698e1c08be3de7f86fb1a844b369fe8fc732501b5b922bb826d547a6fdd0f91aedc1fb5419e84a18afd9117a921f7cf4f05f84ad4a03bec9cff464699e2ddf3ef52ab34895431b56fb7c1389f5d248d7cf6fa775787a9
def bsP_4_1 := uBSP 29 0x23622054c28600adb49de3d851306ad7465ff22dfbbf5167e82f3419be0bab486d99be9234496c3fc16733937f519886181b6f9d051d529bc2aad8f1bb59dc3d008e8346a3414a669e54e27cc9c32f0412c8fff8c6a50fc0a3554a0198f5b5adf2e0abaa470e3992434c351531f8b7b73d411cdbf8ec199225e89e416864ef9734a5021d72b4b90336f57262be2eb366df8430ec045db26340557928ba6b490d2b31adaee1893b09793a133808c17a8a3a40088344ee7f94910ed
def bsP_4_2 := uBSP 29 0x42c62aabb318efe130bfd086a1a3bf946787d2cc1b642d152c7101c258f7c147a15522e051e6550b9d1f9c1acf59ff39e1d8ae833fb795759874effee47c6b671ebde11c25616c31f62760a00c11992b48b71bae5f1ce4f2975899ec1f06a302892fe419421bb0776cb2d58919cfacfc3233e3d6f28f50eecc5d70d52e21752426dc90234abcfbaac6ff0255dbdbc95c3a3ea667f89190bf754d382f3c3ca3f3bf06297d8457e19faa8452640132c8ed5e9a47be15075d24c5421
def bsP_4 := bsP_4_0 ++ bsP_4_1 ++ bsP_4_2
def bsE_4_0 := uBSE 33 0x100c7980f72ba6530a77bb533aa26dfa15f1f567c0e816837a55b14d7254df34ed266075d4f2b65b65897e875929fc0c1ba24e9401fadb6cb671ff10156a53aa8ab4360807af4917278119a9ec162c2b59db597618c33aa1bd09e1a262bf94c9581daa80c26112f44187d3e341c2ca9da298fd6b236bf0c756716551a758757546fa9b90f23844ed7366edd131021ef9ed101e58e58495b570f5dedc60b5dce1ab618744b42fd8e18b2f5b39082da402e9b907ae81bdd3e15d3ad920dd3d7de9286eb66e5adcad37ec07d6d12a5e729c625e5b66e23096a0ff98d35d3169db571040128785717c27286a5771f75ff8d89ee13a70d31e954de50b4e3afef0a3829dc07d0e2418b84ac90660cf
def bsE_4_1 := uBSE 33 0x82e2a0848c2642b6766f6c20daf1192e16169f410d988c2c8ead0ae51b4f91546909c4ff622bcc711b8d8be99bc22571ec8cebc86c192271b431e1ff6657cbfc70efac8712ba2a2f5de6e649bb1fba2d3843512e6f5d2872dc624cbdb2c80008eb1521359e8eefe644e2aeeb2b1179d52e3a1d1ce0f92cbb5334807c50b97378ed8cbb65689cb5d6f65b21f028c4515046df3f1145fd3c56e152758b9962b05538e4b4762d87cf982a67af5fee5189d14f6927d2f45105a6502cb0ec0e1d3d8eb18a32fd5525998cae5a66f01ff1ea8d0cb21ab30ef8a75c857a03753f97a07526fd524a8507a4f8f6f2852c120034fbc03e03b2a676aaaaf4a9b6c3190f0b62629034e6612279a9bbdc122
def bsE_4 := bsE_4_0 ++ bsE_4_1
def bsRem_4 := bsH0 ++ bsP_4 ++ bsE_4
def bsP_6_0 := uBSP 29 0x2f27a8c38ef2a712074336e5955aa2c1a677bb02700961ac8c6b3eee71f73f4d96202646bb6e53338e4506434027f2705b8f3a735a34a88d9ae3f7a58adf06892186428e887fd1754362026808afb95babef62ca98a88ca336117522743364b4dd5325f9af3d0fa2cdfa534f29995f9f17a0dce3d0dd1a7e6226b80d58a34d61f28f72f1d3c51860c70f46f0642ca1f4c3c50fa0b6cebab238fb65b54175ff5a89e5748ca1e139e946975bfb9bf60018b1c13d612c29ad393838e
def bsP_6_1 := uBSP 29 0x23622054c3005c6cd77ae4377a46904e88a9bf316212036bdf73b96fc3d0d1e142d165ef989e542ae141e79b9e8ed3313965300ea86ae71afe161ef8474cf155cd75464812409d4597d1d061599b4ab34fde4ef01ce91f10ccc951cfb19723ff95318969816737ab96f50ec0613dceb5f34c9503922ca15f502090ac1ff43f505585105e422bc01dd55f1223ac644860d6cc5fbf9684a6e6d109ad3e64817f21b77c3ab1a34ca1f1362a9fe0e4a96a40886164bb1ec0ccfeb2fc1
def bsP_6_2 := uBSP 28 0x5f168f4785ca84f21128f2c904a3f9ee5e9f7cd81ae00107fd4a3d9ac8fb9bb407c151f0c905d96948b2d94c6a23d0386ba7e48053ecb4be60e1b7a71bebce872a9d7f7b5f768b54cb52233d26d8a8bd52deb426d397dd57eb1452607fe1d87d8de680a4be7043211e55109c56b9410a85cf38aef8b95fac4696a18e08afc929a7682aaba91494467c64c5ed06c76ab4fb4edad9cddf4b8a71eddd4891fe07f34be01ec987c5ad0fb196f2425b869c37c8884e9b
def bsP_6 := bsP_6_0 ++ bsP_6_1 ++ bsP_6_2
def bsE_6_0 := uBSE 25 0x40483454305de9c6e182b7b0873c2d28110b203a1cae29f5563a7121327ae2d4c37e84909568b69ad82c4732aa5536f9bf29335eb9077f337c5f8afac0ebc0dc6cdf92b4e731d9b619937fc228d2d904321008702f058096c2ae6d9df71cfaade886f61942d96f8479be6b682edbd7cf442930115442b4c540e435d8d23bafef22e06b362220d55cbc32d0f110dcd4874c4b71ad414c13ddcd45d362a4e5176d7a9b8f6df0b158a8e50f283dc6167733c9f90327550ee37fd36be8b6768a3bd9ecb402ee2cf2b277c37af
def bsE_6_1 := uBSE 25 0x3636f7d9e14865f115ef709dd7d90b4574abeb5ce54c14cb5b835f4a2d0c9254db2dd3b5968e07404aa10f158a1fe92de8d583f0f4b3eab804eb0166f2ef9828c4ad1b77211092d34650dfb9155c5ac14d08cb917edf5e5d6f3c690b00088621748a07540087be06aa5fca575e0111a7841805df2ea73e8011092a7c2b1bd44151edc6f6365b519aa85fa48a3eeca40016f8a1adb7fd8673b33c9275f7f77a65624564782a0c6a3306a3f9eec075583513720881d94e2f16cda279658089963cc1d3dc38e323fe08a19d6
def bsE_6 := bsE_6_0 ++ bsE_6_1
def bsRem_6 := bsH0 ++ bsP_6 ++ bsE_6
def bsP_8_0 := uBSP 30 0x44b5406cfaf5856c359509aea651c2416e83737301851402a32c75aeb89bbba61b7e15415cd288c63e9043c389eeaa721320e09deb58cb14a6c77575afdef4085a0e549ab7f00c308943f2b434a9580e4a5eda147b2d79c7ad24278f0e928ee9c845020155d038901bd80bb20c9148ca11ae70a74e8dd24010fd40e2f37a24275e5eebd0f1c960ae55483c34f9a5bae1bebefadcb9434e4cb40d269df3fb5e49b0beef360f2bae901e68246ca221f7d609bdce99d231c24288377528a440ea4638
def bsP_8_1 := uBSP 30 0x2c6750c813fe18df7ac6a907f333ff34833993811cfd768541070d8070114c55f35c7b0ac9b29f9ffa2dd144a03eb84cfff2e00f14aad422c750b1a2b826b60b17e2ccba60e341b67220962f9b411b5cf30c96690f6cba7a9ca6cffc779a852c3e137bd7b56d4b8fe7f054cc569c89863b64f1c89bb5cecdf1387064f46150543e9e284043159171faf457282c39bae1e44af51c2313f997e3e1bfb263ce2cd3477d477d4cdeca0893ee4ad780e96034c8e744b0b6a096d5d4784728978efd76ec
def bsP_8_2 := uBSP 30 0x2f9702272a39418040b5bb706aaa0bc320ab6fd33d6208d6ac94d219698c45bd4cd940775959a65f468e7fdd44037412684e3055167663858f0d89284fc08baedf0b5fc01b9f11f3a41eeb0ddc3fc80033bdee269f3d74591f2f2a77056442c7835e2e6eb0fd4e2bcff7433b229805de094ae106f400fffc21b9936663413e45f181b34cd9824b617e409c01c875ad78bb8dd3deeb70bcdeae47cdd4efd4e50f588e4b1ab8f3994f8083201e7d354c6733893849823c2c21ec75a43b9ea3b098ea
def bsP_8_3 := uBSP 30 0x556af6c73fc571b141053ec983f79872626ac2cf1c3e40ce9aced319ccc9782af19c3d458ebed5c9858757a90c5d2859bd91ff425765a221408116cf90ca7e6eb934d2408a295b9a9d1609deb8640ee18661e3e2bb27e3d9f733f0fe8dce9200a70e0a9bbe9d38b58e2679908a8781c90b5b8a62fdf4d82d025d70fd6106f02f9a5db18856b252eedc6749a3a7a15ff266d5c9fdda250becc6194ed24f21c22e405afc96ac0e3ec50dca7835886d681860f2aba4aa63fc40ece503ea2be3dc2037
def bsP_8_4 := uBSP 27 0xeed95832426d8d56e8638c1c683a548d518be90028827b028b8bc543fe4ab8e14ca44fb9312db4f413f7f0451862192e736f790aab9f5aaae4a7d337ec018e15dd0610fc2d72919d4b54e6bb15448904922b4f96fe2e8d72374db1c4208ec587fec12d679a44b050bb770a6b727002a85a2ba68140e9ae50db013acbdafa4f1c9700fbb8b1c02d5597ab67b7c357c6037f6073c91c1ec965699bbb8114e94df7bf6531cf004e2c68f38c5f4b258
def bsP_8 := bsP_8_0 ++ bsP_8_1 ++ bsP_8_2 ++ bsP_8_3 ++ bsP_8_4
def bsE_8_0 := uBSE 34 0x24d9718ee239942c4e5918572e370cc8b5a2c8228177e6dbcb9d350eca900cdb150934bded22e7edab53cf9a696841c6ce9685da525dfe7ace80d99eb1bc5145ceb100704535a8f449812ea6268fe6b84a8f6ed1a5362d9c33fb88a843d256cb22192649cf9398612035e36841ce6e3cd969447b96c6132edc2c7947e05187dd4f34fc8dc5cb72466fff4c5c22f322652688ac85ba56435e95e4dd7e7a09d4fba8f2e5f2b3e550e1decca57d918047dd6c6dd40a14792aba2a20a10bb233a883bd823d5bb6b2d760e3d87e0fbfa9289cad232a3b3e7874414572b1e549f78e8f062154e2a4e88d6c1c269efc45f6f4734bb22e0c50488b316549296b333e9218286daa7c85d5b332615554223a65669d733ca05
def bsE_8_1 := uBSE 33 0x7fffa13fac90f9ab4b537752dae008d293a750cf2f72fb42ec45b11742d167a1484c1e6e54466bab7f705f560bce12196f3f9096943dc7a1f6779158bc5cdf40f33757bf07a617d084d4b7c7f1d2a62ac30b060222c41524ac96319343ac3dff209ba2e2b6b9b7270fd11e12b1b36a506f2d34aec9c3ee0c132e1370801eef3f67c33f81f81c747a109efcd2c9f9c5bc7ba78e7cf9cea0150af5abdec77b348c58cd16cb7679b9c3cd875f9357d74e2344160be1e7dbd106b307672dc40db455491f1c2afe3f93621b31feb3e8b846f10918dc185083c13914e6914455c73b29283ab23bb838189f314485c18306a9d617bb31c1e08d93eaf853be90d2ba9cb54c359799cf8693a3a89afe0
def bsE_8 := bsE_8_0 ++ bsE_8_1
def bsRem_8 := bsH0 ++ bsP_8 ++ bsE_8
def bsP_10_0 := uBSP 29 0x23c3ad5c09a329cd90aead160096c2054b5fd225073ed30a901c66c4d3bc507a2d61ca441890cb492b4ff1f4939415802fd4d14a9d0020b1d82d58a81e8146cfca2de8f07e45fb111bcb80be335e9bde686a661799fc79a7e8c8476f0e1bc1bdef57c1dcbe7b913fd9d3491ac2f1cdb20c6f752792915a1a8b3085479d6e13b517182d7fe1bec9a552c1a9f207cd2039e04ffd2dba24cef2c2f8f51e1338d94ecccbb041b2aa4c66c78570c65c40bc6f7aa88867c8fbc075f12ae
def bsP_10_1 := uBSP 29 0x23621df91ebb332d9a6c576d0d7f679154d30ea414045f4cb07463da7ebf53feb259721f16aa0574cdf5bcd6f5be01466467d338a418289136dec023b2519acfd112354b953699e54ee380b54048f9be660ebeddfbe565e8133c1874a2b0b71517d23451524b09cdf7bac171a631889a2469b5d252d8d28d6b99691fdd77d87d9c125b00b68bb6f87c10fed72c6ac588d1cf722f306e73bb2bc237cb3a7b3ecf11d2d892949b398cafb0e7dfe5e64f4a765f8434d84e4e729d972
def bsP_10_2 := uBSP 28 0x59801e1b9cf12b947f7ee1cd73a7b511180df3e13136b4670df31fcc9f0fb86e42bca7eaa07bdcd60fea64d1c2a7cf6685f027fa4a6dc3150780421acc4309528ce6529ec2bc2cca54279647afd46320ca43ee78b1896071fa78e3a3a814f99dcf8c9e7102b99f71a7be1a318c2eebeffaa37b7f519bdb4881b1129b9c115ac8333bcca8b49cbb3797dccd69ab4ff53c30ac58cfd647079ea8dd8b34422fce82326aed9b5f7c2c4b12b4220dc4272f2fceb6188f
def bsP_10 := bsP_10_0 ++ bsP_10_1 ++ bsP_10_2
def bsE_10_0 := uBSE 22 0xa03a527833d075ee567a846626aab0fcda3198643f3194a1c4c78affbdb3649e89dcbc34ee32694d31c92a6bc790da71b3d1024f290182c0a3ef4a35bb5ee8422dc9c9b4b1876e4488f31cade072cfd1d9807a3b346abf8e4e6632c500de4957f380699eca40142f3b2e757b2f038af441403b34bd50be058650c11d6be3890b1370a00a75a59068326f2c43570df5a792469540fcb9fd9d55c629bbbd51eca40241c114d11863f710ab6fd91f7104e89ff7
def bsE_10_1 := uBSE 21 0x724fb9f2636d959f1c2285b242d49d43e4d03be5d5fc30d1c2dac072ae56e6476a2c127bbc7eeb2788aeb4fe2a9161fdf59314ce47ddcf671d865ea0e625dbbfa910db40b282265deafff8f33f3bd49969e5601cf311cd79b20da024bdb3619850b79af925d9901fe5c316bbfd1414d295e959a7f8df4f4bbed92722b76564bf708a28b44b4f8cf3f905583b10323ccf0d8b54adeb3c121b315e9abe88670847e9f2b9337942fd0feb55
def bsE_10 := bsE_10_0 ++ bsE_10_1
def bsRem_10 := bsH0 ++ bsP_10 ++ bsE_10
def allBSTree := BTree.ofList (bsP_1 ++ bsP_3 ++ bsP_4 ++ bsP_6 ++ bsP_8 ++ bsP_10)
def r24At (s : ℕ) : ℕ := ([1,13,3,15,4,16,6,18,8,20,10,22]).getD s 0
def lowChainTree : BTree (List InfLink) :=
  BTree.ofList ((unpackChainsMR 620 144 0x8b25e40373f6878f3bd7ebe7159d77fd05021df6e24e1032d677547cb3cb927de148c45ed454149eb54b91b434c561f4f4edc8a3e99bb7584122628efa2452c5289e44865bee4093bd0cb54d70440fefdd084d1d3e80a310a120da14433c244ab1285b9058b226bdf307ebcb8e41dc6cc86d21795582538938174a97e79b4b2c557c66a6d6f7f4d3c4c6fa9f1d31a5b847a2ceee9ce655ae3790242b09a246980fb051b33fe4fa9ce15b1280cb18a1340dcd9799b734c5b7cc7ccf4625cd956aec8aa7e2404ed99c4137f81f351398f7478caf72279982df12ed987135b4d3c45279103ae5e5858011716839502201b23e723ec9c3dcbfc3877d20cf2d31828637bb0757477859b94430d8a959c2caf2efd5dc8362dd1bbf29ac344a18d03e4f4b2cfa15ea684afd6e6f1a60eb092c65214da7601c3735d78d4b0312d8aed152185878af269f0b1e848e6200384b84490d9fdfb280f944cbad3a5ca976ee0639a8ced9948310c6f870c52582d588d94b639c7c32d02c24b7a60601d8119a2210f20b8576922a13d26d304e8e38ef702ce63a2b581f3b3437685fb99093768fa18930f0cac80c2cbdadd12d47686b1c86019b1a2180c734a3ebbe12b26edd1b1df4aff8f201f522d33fdc8c9196bfd26ed772e4248467149e1405be5d10c0071c44359920c43586a886feacb3f2e796d26914fdb44db21aa8b374a9d316143f8a9af485a73cbe39282fc1ecd6b6209acd48869ca23d3ae5ae1993be00f7cecbee0be12d16dc4e59cd1c358425cb8ad3b7809da2fe1c769770ad088c1a38814a7ad7ca5ca556eb88f27e6c93cb24d53ea664bbbb10506d8cf48c823ff14668067011cc1d14bf536905d6a5378b252eec1fb77fc7ebe2e075690097c1272363be14af92f46be9e5472d252a170cc9c8d5549b7600eefe75a2fe4d370a7d4bcd48c2fa65c33e11a71654a5b9c65f62e55ff315ad62f26e6197021235ff087d015da697501f5ad33e3852dbf5f12fc7e8f).zipIdx.map fun (idxs, k) =>
    idxs.map (mkInfLink allBSTree (k / 72 + 1) (r24At ((k % 72) / 6)) 6 (k % 6)))
def upChainTree : BTree (List InfLink) :=
  BTree.ofList (
    ((unpackChainsMR 620 288 0x3ee6ffcc66332ac2fd8e018570e9173a3a503b7b98179c1939ee35c276681d5e7453918bb5b117f41abd139e187251a9c223e37e379a96628fe8295200284eb1fefe2bcb92fe7e3989cc78dcb36c5455dc30a21b511c0ecbf8f2b6916ae53dce1aae3a951f6858c89d263a2ddfbe55f1130f3da526b17bf4ac919475c2a0cf406f01ec24cbf9fe4056e5bffbedbda91df67421a9c8d6e7a7e0d4af277d1c418adae2dd5e3a0c2017da04ee78019f97b3885cc8ee59f10010aa949397dede813fd2e232bf1502c47ee2c4d1506440e192a8b0061a5ae53ada2b49556c09e2c6817c1e5a9e1ab761ac5787f45428caf0891d2c6858204cd92b29ab8111e1b729e42d111eca762f8073f72bf2ba1ae3b6274a06a7e2f9a89b1e10c6805176192bd93f5e2c465229764217a3a231c365c184deb35ceadabb703f38a6f8fde85b040d45f95055a050f26b984d286224e8623b163c3edcb41a55433856af62750a0cd470a5009ec74876cc3d55a853c6b2387f46f726da03f7357bc4a9f9d71da1ec9cedb966fb02801ad34db4880afe19cbf2deb4b2681ebd6f9f5a94aaf30e00fc5ecaa1bbbceaeff808693bed62b461eba662ce13b7509c2e04a8789e972316d64f824b52c909bc34684432b78e0e85dc83829e6c2d3fed8082ef25530839fa827f5cb013045cf782a58264642d670d4a983f2d457106f1f8345d10679fd6c8e7381e95778f21be57e6f28f2aea746efc24a21bb666a27d1c63999774a5fa3d865c6507ce6da6e5cf7c13bad9b1ec41717967550a86f551444eeab4fd42aa72f131d347cf0e2f25e29c1d67f39e25d6490ac9953f192a9cefc6988f984a93028328ba81200efe87a57ce8d1d706556386f2bcdb17e87499210698bb363355a8b1bd9d3392db37a4b25aae0a824c682505e624e5620a72a4dc86dfe6eba9b7b04d144c200802f3feaddc4b7e4f56ec876e720b5d5f7b5f17a46f4b625be580eccbb0395f6b9fc18edf372e2198d42fb230f00eafb0af06d63e43c9ce2e09d1178737d2ceb8ad83c0b39ef799f2607c8bb0163c822e73b7fdeb448ce6b916603f9b2aeacb8f7b94682d640d7e463384d2f298454d07a0b9a01dba1f7fbd0139f52c5a54c6a81f3cbc47c5a26fcbc09881cf99ac4d1743ecdc77ad7789681c2fd83e6a037e838e41fa266b33f5f496de0144c41520a4246456c41d8a52f114f7dd1afe1bf38f6fc92fe14ffa758f940ca8a03ed).zipIdx.map fun (idxs, k) => idxs.map (mkInfLink allBSTree 1 (r24At (k / 24)) 24 (k % 24))) ++
    ((unpackChainsMR 620 288 0x3c6735256b7881ce9f7fc877a688ce7c75e4b1e3a8a02139828bbba52c4b542a95dbd072e9150aa3c1f45c9151c3743806fa59872faa2451ce14d764d213de5a28482fd65bd75fb2d2f69d76b92924b9cdf09db0ea2641b3bc8ed2360b2fbf601abc0fdc6e55ee35fc8cb42af68ef5148e8ce76d42178c2120ee814a36f8bd01a03590e510879eae4412a6fa69636024f840a3749257a5ca57dbbc9809fbfcc381758de8eeea653a1f12d0ce5cf0194425ae6c77e76929ef9ba515025bf7d9853246eceeb9a2fdfd26daaf27ec59d9a60ed250fab35055842d72ad320fd2cee4b37c7e18fd3a51ed2e7ffe46ee694971c0ff292ccb966dc615841778226c32269f4f7cac992f8d623a9f0ed7260cfcda030ac98580fedb6a593b47b9a4ba92e1f57d6e4ac43e15f48031dd016c294073389e610d8683953266927c81b38e3d6d7b4a8976d081acbb4b7fc22e55767b32f6ae458ed14513d15dbf078ea13aac345ed18b507f8f73326489e165887700f7fed770d6ec1a2f2f6c915df63c4ecddfca4082f88c9408eb3e5c3ddc3eb905fe4643ef499a6350e1768bf64a3005783a5a91942790be6ed6bd9a621c49763794521b05a069959fe44dec51741bb94a194997c8e4aefeeae4e750c39bf375090a7513b5959f62d998449e623dbfd3aa6ab715720655924d97db6da52f2270e15c4f1b27528adb179ea6a274a6c8c838aad124e36b6f5cb5a41eb0a42ca770fb3e45235717f64c74a004857bed5ac22def170b8642ad151904bf3cec41922ca949d038578882fb51933817d37bb73caa2eab39a4f9a58242451147f67b009c21c7f635d0816d9e5e3163073fe5fe25ce275b068c46d47a79a40dff6085df4c0bbcb5d150b8ecadb538dae5d692a5488267a8c56f054a9063e069e4b810c9f14f52de1439327d6b75789df7ac9ea1f1bb4deab5993d4075843eabad82fa3dbb9ee8e19e6e326bb40c34fafed5523aeab26c42c22535d3774483c47c7768acac140e6c89e486845e188cd9335f8036d3f6a041860a618bf1d3dfc52482c6d0176abfebbedbf2aa4cba379795986613ee44c222d6243b88b0fc930d3df6c027df8c05436d1d1efdc449279e14664d30c7d70277964a77e01e2772ccd96f63a379f185675f21efc19168185d75859a19891420efa9a6029c500e80a645a5bbfdee02f0653563d99b833cff60ed81ae7326d8d688cbfba512f2a7dcffc0b053afd52a7eb).zipIdx.map fun (idxs, k) => idxs.map (mkInfLink allBSTree 2 (r24At (k / 24)) 24 (k % 24))))
abbrev lowChainsB : Bool := (List.range 2).all fun ci => (List.range 12).all fun s => (List.range 6).all fun t3m6 =>
  match lowChainTree.get? (ci * 72 + s * 6 + t3m6) with | none => false | some lks => checkLowChain allBSTree (ci + 1) (r24At s) t3m6 lks
abbrev upChainsC1B : Bool := (List.range 12).all fun s => (List.range 24).all fun um24 =>
  match upChainTree.get? (s * 24 + um24) with | none => false | some lks => checkUpChain allBSTree 1 (r24At s) um24 lks
abbrev upChainsC2B : Bool := (List.range 12).all fun s => (List.range 24).all fun um24 =>
  match upChainTree.get? (288 + s * 24 + um24) with | none => false | some lks => checkUpChain allBSTree 2 (r24At s) um24 lks
def finTU_1_0 := [mkFTU 1 10 1 0x9b188cd19a712c8712eb716f7142b1b2,mkFTU 1 11 1 0xb6831ce20dbf5d318261d464e035d750732,mkFTU 1 12 1 0x4efc84646747d6a5011b8e748fffd72bc879d976,mkFTU 1 13 1 0x1c109501fda628b4615516d82d701583d19a7e5d09f7]
def finTU_1_1 := [mkFTU 1 14 1 0xdbe20e8efeb2682544966d861d0af21d1c304e987161099b,mkFTU 1 15 1 0xa3557236fec75c41ed11abd0e278cdf1f218b6dc63a7f3b865db,mkFTU 1 16 1 0xef09c5f852549268dc25b127715e763c7210996805ce597379d3eb2,mkFTU 1 17 1 0x606f4697021024bccea2bbf91972deb64768786a65d4f551e1e645eb60363]
def finTU_1_2 := [mkFTU 1 18 1 0x1058953ec745f748fd616f0c4198480d38675bfb4149504a0a685fedcad0a37376,mkFTU 1 19 1 0x284622062c132d120d2ed06495c18e7ea236c54eb83508bf8cd4b676c78ecc29f92959,mkFTU 1 20 1 0x9b7a5011330dfb127de5e529714c75f87542bc9dffc76c4e1e5db2015cd207bf1ec56024e0,mkFTU 1 21 1 0x2d56073af50a55d781ec055f25a5415b69430bdefb126399c4fc740b966e7c44887bdeccea2d2dc]
def finTU_1_3 := [mkFTU 1 22 1 0x17e85d6f7a19ee706370c57e2c70b179cf7b23912d3bc2f93929ecff03e17348f7f4c38a4bafeb61574,mkFTU 1 23 1 0x725f695c16e2294824a5543467f621c37ddc02e81be8103f7c943b5a76fa201d225e99cb5b29d5283894589a,mkFTU 1 25 1 0xe3576d779f09625796d6c0888f6ad1ca1001c8ba54e9771570f6a61acbe7799542ad20c2f2ab71efe92ba7dd53ad8775,mkFTU 1 26 1 0x9756a277377b4ba76a4578e08715edc5bd85aae8f22af189c19f4fd9f680a95e2a34569fc42d03c3609b6d739d5489b3874bff]
def finTU_1_4 := [mkFTU 1 27 1 0x3934c106b01c2bd07e480dc65aef2461efddec4a038ae713655765cd36f2190dc6ec34ce92ab7fa2ec6c0bcc112145f612ac6a27ffb,mkFTU 1 29 1 0x292408cfc0e92fd014401c01ec88c45bd1d8203af7fc821856d7700beca1ddb0399ab57f9cec8e22a102a61eda3e1150a474677136d3fce151675]
def finTU_1_5 := [mkFTU 1 30 1 0x55458c539cee6beac8d6f3d0789ea28bd1fbe6cb3a8dea6f77242e89f3a55fad8a4ae02cb4c7fab0bd46215e6fed6d06099de02261f4e5c0e68f72bba,mkFTU 1 31 1 0x10c6abc08393a40b9d9503a92460782df025281897903d4527b1d03b0092738503a1a3e84578998a6f7eb6ffc4498ee2624cb0c8aaf741d82584174afadf51c]
def finTU_1_6 := [mkFTU 1 33 1 0x1a565a0892f4a9662958e01658209ec12de8a8af954c4e21749cbf5ff08af0120f7fe1b4ad8d6e64ede33ceede83c436b9286f9fc4c9b39c154187a555c22b6fc45016e21,mkFTU 1 35 1 0x99e0f9e66726a44580a62887a35466ab6a64f401d2acbdace060125c26823176e5c674bf9ea6bc653ed8fd86d1ca49ff4c2c6e8c456d21ab9a278c26336dee02c93c99f8a1e312dd02]
def finTU_1_7 := [mkFTU 1 37 1 0x2aa66256864e562701bc53359ec42fd035313e97098a835e8a909f762d295682483c6b84fa52546f6d2405e165f81dcda2cc864b596c9f095f228073b6c0b14056d50c64a1fa5b54a8d5e374dc7f2,mkFTU 1 38 1 0x50a1e83c2dd1b59e1779ba143da87b6a10830d14690a37f54c1fdb11261c6a377bf64528c05640dc1bc17b7ab47f69912b92b023189fa53f5001a2dd953d73a0497bfd95ca34157516583395ac570117d,mkFTU 1 3 1 0x1478eba24]
def finTU_1_8 := [mkFTU 1 43 1 0x34c79a7aea9f281c65a166ef597588b0f1871500ed0f64982ef1afe229c5248fc7fc896ba233727eb373786cf5ed8184e2d6dbb1bba9793acd38a0a9c223079132f5ba8d95ad79f53200256451fa63212e31e2a406749b4001a82ca8041c]
def finTU_1_9 := [mkFTU 1 49 1 0x9cf681182db69fb70f680e786f57d771fadf5ab885002d5beffdb439cedc6ef6c14bc2a50bc7480887318a101b97eb7c7ebb3d4376245fe663659517c99c0932a198ea046aee681da8a04b772999413e8588f173228862706f8ed751a6a6bc4025bb50cee2e0ab0b86e052b16f07]
def finTU_1_10 := [mkFTU 1 4 1 0xa7a64842f60]
def finTU_1_11 := [mkFTU 1 55 1 0xd7029c25c4c285866fc693b2da7ccad2841996d5f922cddaa8c7ff18db5257b6b1b185b9ad89bff7d1722287b327c97b5c001e2e92c5e2c7debbee8298b46d20a908b1b80c7c6453b0946e81c2f6fec8bfd7ace2e3f30fef0cfd8a7dcc611a5eb28295a797a9cc7736d7d10b878203ddd4d48dafeb4ec265456a5fe1e5f6a]
def finTU_1_12 := [mkFTU 1 5 1 0xf81ea7d83a5e33]
def finTU_1_13 := [mkFTU 1 61 1 0x2021e6a1884e6dfdba5be6adcd50ea61b314ba2efc4284c8b6fb432a3723af2429758eb80caafe8e93e3aebaff27b1a7ef9d70284971eafd2bf401248c6004639f8c5bd566260fa8810aae45f91e231df3299eabc3086747bd786a7e7355321061856d398ca20eed565d6f872a3e3645f823cd287974b2c4c5aa2ad76f8f983552d71cfa71cd38697a76558680bc713]
def finTU_1_14 := [mkFTU 1 6 1 0x354e12e57229174a0e,mkFTU 1 7 1 0x93564bfb234fbf376e9b8,mkFTU 1 8 1 0x2f7d95f125feb24232648df8b,mkFTU 1 9 1 0x56cdb661f94943b670850585e08c]
def finTU_1_15 := [mkFTU 2 10 1 0xa8562d6f557ec5a27caecffd801f9efa498ec,mkFTU 2 11 1 0xe977da1ed5ef700236796521d02a9f7dec10da795,mkFTU 2 12 1 0x1a1a3ba7a6d1f1032ae5d1fa0243e0cecfb28843f8b0bb,mkFTU 2 13 1 0x1198e3292faa016326df86f0f71d6943894af5915ddeca173]
def finTU_1_16 := [mkFTU 2 14 1 0x18849a3a8d92826fdcc491a3450cad313c43d9b17b8e277aa5f3a4,mkFTU 2 15 1 0x990d36a11a5dfc2192221122123d6b1f7892d495dd86dae2b2b50c06d8,mkFTU 2 16 1 0xac88a498bbedceb5b3a474c7e0126e6065561d63e33535cc47ff05d3198cdf,mkFTU 2 17 1 0x22e3624e00221fd3f0e0eb80ad7ba5cd86b03ae52ec35fab687c4a3262d77e4663c]
def finTU_1_17 := [mkFTU 2 18 1 0x9c6ddaa6c9c55ed95c05da34fea50fcec93d44fd56b1c6b9b4fa2e0fed4178e92681280,mkFTU 2 19 1 0x5c48b3655ba927267623f0da121147807900b1b09f963c790ae986808b2b352b11cc6701262,mkFTU 2 20 1 0x2f605cb084d33490bda1c14ce97cd57bbe75177bd93dcad1f102f242352891ea4dd4f82ffd7942e7,mkFTU 2 21 1 0x30d90333f5301789eec214c6326db7c4debf2fc684ce1fe2c98d2cfd877f5602bbfcd1282727179cf9194]
def finTU_1_18 := [mkFTU 2 22 1 0x1d093f24e915caf29f9c74a60b41f0332e5c3e26d92d31433ff888925a9891db35f330da5ddb3a71bfa664a828,mkFTU 2 23 1 0x41c69f21be8451f0630a62624829298db4ddaa2b67f29e320eb9b6b816bda510ec4d615bed8e31f7768aa3d1e83661,mkFTU 2 25 1 0x37c499fc5b1fa0d9c81efec965f03be67ca0dae95bd1dc4f6666f037c2ec4453b28aba059d2d375974f1f8466348d88c027c5ce9]
def finTU_1_19 := [mkFTU 2 28 1 0x4b302011427a9a8f7e404cfff40af321384a5c07ee1d9b384f9f5db3f174a89c156077e1a91b20d5832056bb683b302a5245845d2db51f805fe905,mkFTU 2 29 1 0x547f64c7d1bf6d3fffb608adf24ff79c521d5cc93cb9280dc1f59e19eb33463a40fda0236efe336f5784996c4fdf53ea04df21c2454b5fd96999d3f7e8]
def finTU_1_20 := [mkFTU 2 34 1 0x1dbae2bdf6dab2ac6a0cd1d0ac3eadb8c887a256dcec27b7fd747dc21c745a2c185385dccc996202ead4fecd0d1760d17887a8271207579f350642db8a0ead29e30b4c0a905b8d9dcd13,mkFTU 2 35 1 0x4c8bed6b832237429cb32d858cd40f5328e0857ccfc9c1b534df3b71d0d432370d57378063202c603bc63d2f245825ad9f2d7f1b5989ad95a8f58324dc5e7b85e4db4e35c74d3963c45787ebd,mkFTU 2 3 1 0xdf6f6c62e030]
def finTU_1_21 := [mkFTU 2 41 1 0x1e88d74a5409c209539e5c887b5f61f692a3b958a5061143aac30b23d4a664616ff7ad657086969397ac64ffbff84e196dd5836f86ac87d8facd7d43024e965f0a4a3f264075878e46c0625229123540e91e3efca1c06560631fd38af]
def finTU_1_22 := [mkFTU 2 4 1 0x76e9af4a1d8902,mkFTU 2 5 1 0x21ff31601d838f3ea73,mkFTU 2 6 1 0x4d69d879c6f2b762417c36,mkFTU 2 7 1 0x6e8498b2cce4324b19defcb646]
def finTU_1_23 := [mkFTU 2 8 1 0x2eb8167ccf226963bb001cf8ce9dca,mkFTU 2 9 1 0x4be2f472628db31b066630f86df52ab7b]
def finTU_1_24 := [mkFTU 1 31 13 0xd0b0b76dc663da68def39f434d3b07ea583bf3d9d03c087010e4f7455e80ba5f49c773a9a532e27db716dae3d42ce3f7d3b88a76520a0ce1c7c9fe9ca1bc98ea6265320e0a5c9639db14a399088660b1ce35c07a4ec919831b0ec2a7801a9ff3e1bb0742af8eeb4c7]
def finTU_1_25 := [mkFTU 1 37 13 0x317139702edc0f0b22b41b3f36ba74587c84dc282403dbe2f82c6381b9c192bc026f6181b89069331b4b2e4d7c1ad7d49b3576a539d81b86e28b9d39c2512648412a657d8ee704b808cb46035d0857b6b9d19c0da25c5c51a97aaeeb89de99915b4cb968f5d62c099e847c32117b6bdb7267b1056aa8e79314]
def finTU_1_26 := [mkFTU 1 43 13 0x21883e7918ab4ca5c824bc156291401e9754d4b013079a524bc0708f2892044369b3a857090da9822574a6c71388560671fbc383d724f88fcd4ddcf5c44766e23e8dfd08d07fd02627bc85a67da7c68576857c80d353f5c9359803c69fedbe09fb26e3071476e54f5234d521169bd32ea8576af800396ba51f2bdd790c62b9a1e4a3a50f2d549a6c2d58]
def finTU_1_27 := [mkFTU 1 49 13 0x27455e312430412308d867fc7bd38c28599118214a828fd668436850e6f596ff6aeace7cbf9e16fd2ea1e6d26aafac3bc50fc6375a45976df2dc3f054656dfa04d9b8c30a339b03c9f86c7dc2bc6e199646f7d8e73de67379d84a4b474f180347ba443c2ef4b624e4faab39a08dd201768cd479bcfd9bbe917f56dc3e3cf3db01992cafadad21d3b5051fc0821fe5d35acf5407ce22cb4eede6a57]
def finTU_1_28 := [mkFTU 2 29 13 0x15a3252bf53cf196bbd217a9be10e76904cd66df361f82e7af574d2ad1e9a243e682e876975d48dd244ac611eb8e1aa82e0e22aa282d24a6a6c49e9d0df7946e2c1baf9dcbe9a807fec5b277c5694ba8daef768af20d05cd73efad8559f40b04456dd2f6ee7444]
def finTU_1_29 := [mkFTU 2 3 13 0x32303db15dd620a07fcf7b1ee4c7361420de9f7b365dfb372ec82b18b019db20ece69916c3d2]
def finTUM_1 := finTU_1_0 ++ finTU_1_1 ++ finTU_1_2 ++ finTU_1_3 ++ finTU_1_4 ++ finTU_1_5 ++ finTU_1_6 ++ finTU_1_7 ++ finTU_1_8 ++ finTU_1_9 ++ finTU_1_10 ++ finTU_1_11 ++ finTU_1_12 ++ finTU_1_13 ++ finTU_1_14 ++ finTU_1_15 ++ finTU_1_16 ++ finTU_1_17 ++ finTU_1_18 ++ finTU_1_19 ++ finTU_1_20 ++ finTU_1_21 ++ finTU_1_22 ++ finTU_1_23 ++ finTU_1_24 ++ finTU_1_25 ++ finTU_1_26 ++ finTU_1_27 ++ finTU_1_28 ++ finTU_1_29
def sps0D_1_0 := u0DChunkGo 13 1 0xaa31d75fb1997eb2f563a940a94dfb9795ff7172d2841d0348246dd212008619119d5b2c467cecbe8d5f7cde821079f2c21f1afd88f8e70d8e43437dc986c75ece9320f6777ffe378dc93a419fd7451fa6140a852f49053d9d48f597f00e25b3
def sps0D_1_1 := u0DChunkGo 25 1 0x6dd462574ba4a0dc899bcb801f955c7c422d2050bcce68e2557e419bc05d5991a7c68edf0de387bb8655f9e57961c94430871f909a6d63d1314a272739c8324c69ca6b7ae786f929d6f18d
def sps0D_1_2 := u0DChunkGo 37 1 0x3f95473aa85f7702ede0b925ea5284b6f028117349d5ebdb06193d9e8975c7a9c73b48aa58d38337341b8a78ad20029ad7c9a271129bc383b648b764df48fde74df8fadadde6fe393eff1f59
def sps0D_1_3 := u0DChunkGo 49 1 0x3a53eefab88f5872548a584c93f1ef68e283d91c5a45ad30e7261d3b2844582614424c8cd220b3570f2ccd1bad81f067
def sps0D_1_4 := u0DChunkGo 61 1 0x1a433a2d72e10769260fabf87fe466415824f620723e1044bc23786efd4a9ef5321e9894a92b406c751f6d4f8f1060da27
def sps0D_1_5 := u0DChunkGo 73 2 0x27106590acecba4fe0c6c8518393a4b87c4a3e45a48dc1017db49386bdcbda3e12b8578786c8ae7da4ab1fdb40733e00d49f21ecc86e0c00e6a026b77
def sps0D_1_6 := u0DChunkGo 97 4 0x9f712d6215180649466b71e150ab1698ece02ac62bca8202484ccd8287c8e165421f7bef0b6c91b3f5acc278a3c9ad6aed572cc51b8f33204b2e694661e3d21f5456609d27b784982bd1bcfb2ab
def sps0D_1_7 := u0DChunkGo 145 20 0x2a50b33680dff4e15735fe62877ae278b2053e7eac46e24c275ccbdde35b8816b86e317b380ed5b22c2a3e5b2906a4aa161a3ea8581c49401a7e8b5564552c9f9b69c5a623d8caad1b1ca7e2d57fc54933cc73d709ad9f27
def sps0D_1_8 := u0DChunkGo 385 1 0x202e1cc291
def sps0DM_1 := sps0D_1_0 ++ sps0D_1_1 ++ sps0D_1_2 ++ sps0D_1_3 ++ sps0D_1_4 ++ sps0D_1_5 ++ sps0D_1_6 ++ sps0D_1_7 ++ sps0D_1_8
def finTU_3_0 := [mkFTU 1 10 3 0x3a1ada239a338914c0977bebd748e94ba616623b403,mkFTU 1 11 3 0x270392e596727ad7cdc25d1c752ce480e6f4715a0435046,mkFTU 1 12 3 0x7777b9db0a71e55d34a05423e4d440161adc996d78a3661fc50,mkFTU 1 13 3 0xb0c7cd3ebe98752dcd12b0e57c77cffd147939e42ee5cb156cf77c7]
def finTU_3_1 := [mkFTU 1 14 3 0x49892117cfbb6f47509de15a0b1f19ba95bda5fc671e2d28c82f6b89b3d,mkFTU 1 15 3 0x3e9fccb1f16875043046aedecc1a16072e428694aa49c1cf195fa550f0c60510,mkFTU 1 16 3 0xaffc577ea7f89993455146ae44ddb30796a92a45f8835bfb319c376822f5cf85e86c,mkFTU 1 17 3 0xde864a0fd9a78cd80a51f66956b5c0b199c68702ff56db18d6a6a86505c6bc1f00c1c3ea]
def finTU_3_2 := [mkFTU 1 18 3 0xfb4c5912a2b66e4eb5882747998c5ba7a9c79f735eabceedce09ffdfad2c1328e8fceb7e5e95,mkFTU 1 19 3 0x7ea4e4fc9a59d4d8228e2141f553e61b9c4370f6bf776d62e88e08ec82d95e5acbd0b369dc3ded997,mkFTU 1 1 3 0x125f84596fb,mkFTU 1 20 3 0x1839620e98692fcfe4b399b20e1ea403e38e664dcfab3746c0f8090af1c5869331521a15cd75586afe45edc]
def finTU_3_3 := [mkFTU 1 21 3 0x2a07e9a221ef983a3872a0f17b1dbab864cb0414d304dc854b5861520b66c0b72df871b464decfeb54c115950d4,mkFTU 1 23 3 0x22a990653407db843f6a422acb3b895ef80101415e6fb12bd62e582e33d254f14acb57719a7bff7b4f56112cdeef4afc6a4cf,mkFTU 1 24 3 0xa4d41002d81bf3714655bf06ad3d8881a4b7dfc694dd6854d8676390d67ad423b804e13d91e1037a61891119cdf701ecee210296a]
def finTU_3_4 := [mkFTU 1 25 3 0x3cc491402c9787b16978a79f8a447f1736acad538bc43a56bd54c188a50ab9f62c5e66ebef847ff657d65b91fa7a6f6bd8226ffaab70f0,mkFTU 1 27 3 0x125361902e10510bec77ef9240bd520dc19c4c549bfc16f25ce027fb8e7260fe69d330ae8e13314b2061941357f3ff9b170a369a605ac1002156e7fe]
def finTU_3_5 := [mkFTU 1 28 3 0x7950c8f9acab2e5153c3188e7acaec7f11830b1e1e021a5b6f42fc5fdae386ee26db88d7663f8e2d6a80ae86fc7b3dd094d6149c1830c35530d0c4ed5059,mkFTU 1 29 3 0x1a7a1e216e952de54d650e126092ebcaf57dee4dde32b70935c0492b500b1ea006e2c7b2b96f7adad106e93804a98d65d33eb4ed95d533390a3acb68d681942a65,mkFTU 1 2 3 0x7f896c9fa92e2]
def finTU_3_6 := [mkFTU 1 31 3 0x2b40bd1adad0240dfe90f541f4d7d965ade8e96e1e0b8cd5d49a3d144a11b9f33c5005dd7cf4309076665ed0632a313e9520904d14f13c2c6cf546f309c89d043ea4f2eee759,mkFTU 1 33 3 0x1735d96b7a6261fa80db531e69e9a595f50845e8cc0d213400d048f4dfd73ac37a412cc2aba17bcbb7d6043ae998f29d3bc3fb3001f5662b4f87a29beb30c2543a534ae7fccbe925b321aa]
def finTU_3_7 := [mkFTU 1 35 3 0x2e1fec867ef015ff9d5751d6e38b0fa666496fdec2ba57ba9f960f8ec342f282ad8c668514158551f2b2fbff702a0587e1e79539d2e901a71bf10652fc739e7ddf527f4e411cd4f80a7c49d7386ffbeb,mkFTU 1 36 3 0x25ca6fd5e2df0adf9b94915592c77d97ccdd4a52cdaaea33f0d479f24906a204ccf4d6dc6cbfb481abbf2c7916bcd6e87797eab2b02037003fe9bedde5f66f40173d3e8bdcdd20a31c2d30c952b054897c9f2,mkFTU 1 3 3 0xbd1f8ebfa91f1996]
def finTU_3_8 := [mkFTU 1 41 3 0x3dcd7cf740bc7fdb4fcf10494ce070754bf3354abb1f391d5b101b93a4f542c4d1d6565178c0de5f7392562b3c5356eab5b4765733343d61207348197e3537683e793965f559f9874362cb6f11970ea35b6eeb2cbd840b19694f52fd7441c84]
def finTU_3_9 := [mkFTU 1 47 3 0x316a2fd983ddfaa207b621721a75ce38d3c0a34b027a701aadc4bede48a3cfe04453f02426ad32525e07db88e863404a8e83a455bd187151bdb0d2959117ce30f7a55b5b7f9e9014e49bb8fd81d82e89b250972df2960ea329615a9516aa344143b4c0da0523a4631f96a40b0511f58a]
def finTU_3_10 := [mkFTU 1 4 3 0x6af56405fd940bcb0ec8]
def finTU_3_11 := [mkFTU 1 53 3 0x1f6cdd70709454f19568fa04e6fd5c5bb3a3c0490d1c317136527ff8f6d23d1097801f78741128caab0b796bac66a7a165790038ea15ea5cd1b2fcdf2308d7b141c28a87002841e604478ba06b26f737e4df7f96095edff440af7ffd37af2aba453be6186dcc7a879bd27c4468a9010bd91d5af3115aa21a2732022fbcd9f910]
def finTU_3_12 := [mkFTU 1 59 3 0x15770b341d848c8ae04a6b58adec56683e054642a829f20e312c47ae48a291792eeae05849b46845f47866ddcf21d28c6afadc2742f78ae20bdf9e52ed504a51696f6967b82654c03afff91289d4dfe9f839b6010a16924dbe3df7e3d3922e08247c5ffbde137f594d7c50769d856bd6ec27dfac77895adc690f4b54e213d5b7179ff4a22c81354d0a944eeea820619d3aa]
def finTU_3_13 := [mkFTU 1 5 3 0x2261252b80b41c88ee0c6bbc,mkFTU 1 6 3 0xc22625601772445a8c7900c67bf,mkFTU 1 7 3 0x6156e790c00251b69b8d23bbd3bf310,mkFTU 1 8 3 0xa489a46270d6c42573a139257bb45beb7d]
def finTU_3_14 := [mkFTU 1 9 3 0x1f68a0bc979e7914535d96243409e0da48b9fdf,mkFTU 2 10 3 0x218cc63e93d757beda61f8d3abc27f629c68374a25dc47ae,mkFTU 2 11 3 0xecb5c303ea3ca93fe217a1dad7301b851e0869b0cb42488d25c8,mkFTU 2 12 3 0x2640cf98392ea84a6489de61fd7e2bb00d3bd5eab70fbd1cdc0670ca9]
def finTU_3_15 := [mkFTU 2 13 3 0x198b1df1e5937ecdbb27c7f90f1851b5a802bcf49a2261745e76bb6ed6b7c,mkFTU 2 14 3 0x9099f8c3c56b6ca9a2959ba365ebe63797cc23d688cd0285596df432bc9630b34,mkFTU 2 15 3 0x17a9f709b7d720b7604d297df90744ee3884877ba6a8a73d94cfe837085a1e59d34f96,mkFTU 2 16 3 0xabefef061ae456b9610b16f3d5d103949c0a6c580e53a0417f87d4c5770c7b7db3b013def8]
def finTU_3_16 := [mkFTU 2 17 3 0x3fffcdc100202ae43347a51007b242802e5dd3222d3e660b2106637ea1d6ee71d3529ebe0318e44,mkFTU 2 18 3 0x1562ef4b286db83a245380dbec22002b23ee6a9d8efe6b1319806be3d5392a88593baacea852e6e904d2,mkFTU 2 19 3 0x1b6273fca6cc6f4035f3a6fabe3441a2ca892f7659afadd566364fa10aa3e5b05d4d6af473a0688665023f45,mkFTU 2 1 3 0x15a58b749520a2c]
def finTU_3_17 := [mkFTU 2 20 3 0x2b54aec72b6ff331ebecded1301003d48837fe8aa106ba5689a2eb5810c55293743544c3b81039d61c6f3617b1c56,mkFTU 2 21 3 0x8637f7ad6469b4e43bd134a8fcedabe3e1885bb7978cf2f398ebba9cd6f1f1e306111030739fe39ae21b4c20a155be626,mkFTU 2 23 3 0x59f8af1854ff8f4d0b9df9eb12124b2ed79c69fe6ce1f6fcca6131efe612535e76884fbd97bad47d2022976007a57fd34a43ce3632d]
def finTU_3_18 := [mkFTU 2 26 3 0x1373397d7c11676910cd68129bb5e1f96e10ca8d34cdd1ad3b08c6ae34ff30130f1dfe2732d7f54f7b790e8f3458a7f0e4e7b4e19445c050f5688cb3e6,mkFTU 2 27 3 0xf3ca88341c085900eea499f222860858f8c4af5bbb6187dbcdc37ece5560d50617fc7489fb256c2230c71cddf827c7b895750ce54cf3defb538349fd337bd1,mkFTU 2 2 3 0x17ea199a02e183ae7a]
def finTU_3_19 := [mkFTU 2 32 3 0xb1832d2a4a919c820de97028debe2d2932c15e4b65dca928ded1f40343bcf20e81b5954dcc1eb7df2ab63a7d4365b79d0b55f01201fa063da5a5436003bf1ba8b994bc28b0870af9ca6ffbb,mkFTU 2 33 3 0x328284608bf716dd0eed51d36f106830868b48a8bf9a82f5fef02913f957555cafb12e970689596ec29b86028201fa7b2a03510164d56851cc606d3f3343d84bba5d6d90f5b4a3571593d6e751574]
def finTU_3_20 := [mkFTU 2 39 3 0x7fa79e5dfced8a0375ec326b5fd1b59e2d79742f829eaccb25b1786b0df97f6cc589e02b2c0e497707e8a3d0f419b57c7531c8e9ab112f1a1e648de0e94b1f8c666b5d804065fa9ba6d95318b91878d14786dd8c4cbc9af7e38bcd18ac9c]
def finTU_3_21 := [mkFTU 2 3 3 0xa3c41e76b416e8ecb0f6d,mkFTU 2 4 3 0x39476d6549eaa72b3b693fc66,mkFTU 2 5 3 0x6ddbfbaf56a79719c9353d2163e2,mkFTU 2 6 3 0xdd210dd4b338350acad0971ef05d8de5]
def finTU_3_22 := [mkFTU 2 7 3 0x91f0791268734826829a11d1cc6c1f10b726,mkFTU 2 8 3 0x8d5f5d5d3e46fb37526f30a9663e2b9a686b8d5d,mkFTU 2 9 3 0x47b1a736359428047fa2500be53e42066162b8b2fd72]
def finTU_3_23 := [mkFTU 1 33 15 0x4a443e6f1f3cb3f0b2f78ea38c003004af129c6130f7d78c91c7bf8784371bb3890ac5afceb44bd096cfba10ffbb062c6059b91467cd01c86be629cbf8bcfb5d9c4c66fdbe0e1b72fd0627b9d1426e40be76138258bb46ea2d7a3e5e6b227fb2be19985142c05c101d0889d28724dbe0578ece0cc96]
def finTU_3_24 := [mkFTU 1 35 15 0x245b083fd511ce44bc109ed911ed0ba091671258ec997a344d341ab0562a92501fa14926bd59089d542f98a80bca3c0844dfb57ff72e5844c2f1cbbb50765289948a1e39dd6863f0175a1b309d3d1b1ef5d88873977cd35ad1742e1f4c8db84e1aca145233a22e13b3b30bcc2acfd221a1b898f2970f80172fee97]
def finTU_3_25 := [mkFTU 1 41 15 0x11353b52f98c95985892699b5d0cbe8c8e93a85e4fb1424fac4594767ba305020eade5dedb08b8ca200f636e1d2effc3186717ef5d2f20e304f4ca40603fad148a42845c569c47dffd6316d246a28befb5da6ee2f03417996f9a4e266e416287fd17bb9ce7830fe6241fd2b35e642f0ba7fe28f8f321d0d7bf363ea5dc3033cc918dea9eaf6101bd00154677]
def finTU_3_26 := [mkFTU 1 47 15 0x1a3ba845bf0f26c93a6242ba60287d60a334c6aabe02ef39a92c67a653f3a8f97a9c99eed18bf1182c725b53ed63890b73efcf14924012f26a33ffb7063b6cd4e1da1592f81fb1c3f728b77f53ec6c7b441b4ed26157747ac6fc52fa33929867ab31ec750774ece68904cd3de62187c79806784641c9e8d5932c75172161ae7c5af8c52ca3b212564e11d832e9ad3712bcaf0113881e78769fb751808b]
def finTU_3_27 := [mkFTU 1 59 27 0x5167510989b9002db528b18ba485517fb5ad34e8d9d46d20529456b4f468d272f539d88b5e1679aedf638fc58ff936a9799b42185c3f60fbc13a231f383190e723eb407ba98c578ad4e8ff0c0897ff670fd4055efcd3c13a587c52f049a10c28cb798300400de18dd8bd834bab9cde597a546c4a4b8ca20458da371f73c1d66302cdb0d31e10a70c44d30711fcde17b514381e30e135aba3e23c72a80654d72c60ea51f72debd04a608319ea00da192860c63d84f6d3c379b9d3ec7d63d8fbde59a3cf3d04e10e139d6aec3bd657746892739b13f283dbb395e03189bb2e535b527b1c1a0486cdf857a27b04ab93a607]
def finTUM_3 := finTU_3_0 ++ finTU_3_1 ++ finTU_3_2 ++ finTU_3_3 ++ finTU_3_4 ++ finTU_3_5 ++ finTU_3_6 ++ finTU_3_7 ++ finTU_3_8 ++ finTU_3_9 ++ finTU_3_10 ++ finTU_3_11 ++ finTU_3_12 ++ finTU_3_13 ++ finTU_3_14 ++ finTU_3_15 ++ finTU_3_16 ++ finTU_3_17 ++ finTU_3_18 ++ finTU_3_19 ++ finTU_3_20 ++ finTU_3_21 ++ finTU_3_22 ++ finTU_3_23 ++ finTU_3_24 ++ finTU_3_25 ++ finTU_3_26 ++ finTU_3_27
def sps0D_3_0 := u0DChunkGo 15 1 0x2e7873bddd37ea17d1ae2c87158806f575fbeeefe3a49b15c8038ba806388ccfd38ea80f9b7e8ecd17c53a67656a31c4e4997332b210a41e021b4d82a9623bffad4305028393030c6d91867ef38f7ca9aff041a8815f2f29b36e0d3b88b727e25977f5cd428b700d425050ec92e35377fa85a595bed0c15846297374e87c570b70e53
def sps0D_3_1 := u0DChunkGo 27 1 0x1695ee43f32ceb8b8e44e4d9f55e44c07acde017ef1e207541a3b7f58aca86f2629aaf142debf864ae48d1df6a4e6d647d5d5f5a28a90d508f0402d18f3bf6b8d85eb370c559c63b45bced1a52d4343565d8576bd84aa4032f0c2c2e6d4ffa837109351aa929d598532d42181f260cb061e0eb43f0921f3e25aa955d8cebeaf5e908618a3fd3dbad80ed2d7
def sps0D_3_2 := u0DChunkGo 39 1 0x149d44e3651d11daaecf6f75e896e09d0013ee0235abd96829604955e7cee359f5c2075d01b0f19afade9dd19132ccb4f381dd2abd289f9b81131b1b782df431c17cf8224ec18f30985c2b919001053c6b29f487e1f0de7b4d9cfeab10f9c9d71fbd087afc076a5587862c00f50ac069bcd3b00993ad422d38fc735a73c2e150edc5fe427
def sps0D_3_3 := u0DChunkGo 51 1 0x2668dba83165f686670b63692d8df1e60c64e1ae0d3236a23d680f472e22532d66acfb301b5ea9e86ae03c74a5d3ce5dc154712d827e3d5e775b9e4e69f61cf588ee205fda507fe9b7009a48fcba5585f35f3589c5b4edc21b4afed37a459bd317c50ab
def sps0D_3_4 := u0DChunkGo 63 1 0x2fd7d9e5b665d6897fe0c1b7463e74f5f1edcfbe4685d8871d0d8165c3c8a47e7ba6f9c897168f4faa615a3879fd561da908b39c4139b49a5592913f97566312531abf35a5ee63e0a44e86596b326fe2cbb00777f6906a80b3b9d04d0015726e09d394c9c131c02ed084f75
def sps0D_3_5 := u0DChunkGo 75 1 0x128192b04a93b9f53d9e09b735334ea745781e8a2f621a27eddf0ee5de2ceadbbe6316ec0ff1e23006271c23e0eee6f285759a7e7d1f901bb3ab7f7d89640f031256c1393e6615bc7e29864155a8087933058d6ac741c2a88aff1
def sps0D_3_6 := u0DChunkGo 87 1 0x1353012f8c023e4c12008b6225789009f07fbcd6f604930d37024744c463d1509e9f32a23007030e64fe818c0ea2376a1a4933005895ef49ce30af
def sps0D_3_7 := u0DChunkGo 99 1 0x26ced24abf6c3261c3ddbee3a09d847f4581993536155b9926d9c7333cab0cde37693aad82113160ca4729c3cf2d2708551339a7b83007ff09d6763d8cc05786dafba86b
def sps0D_3_8 := u0DChunkGo 111 1 0x46d9603168f24ca56cbba81a4bfcd0b6cdc0b12b8da75a4c9df7e680849f38fd9d8f0e13ab96181916fdca94b3099706e272280e8203f8b
def sps0D_3_9 := u0DChunkGo 123 1 0xee309f12f0ef148843cb52f2573d6d7c79b552084f0cd9123ce0bd7487e02749b38776fa8567da17c3e312572e4e0314ed73
def sps0D_3_10 := u0DChunkGo 135 1 0xc2c412ffd39ab6943fd90d66fa5abc42aeb2839a68c74e1bad41e0aba05a3438850450f953ed669522827200fa0b967153dd725
def sps0D_3_11 := u0DChunkGo 147 2 0x55d32794fdd332ca3b2b4378cfa6c91470c76b6d04e01dfdcd1737471d560261ec316a853b19f90498119ad480e04fea652b6da6a4a06d5b3dbf5f3a49abad822620e75ad16305eaf58e81e316f2473d
def sps0D_3_12 := u0DChunkGo 171 2 0x1d7913a44a29f4d6ccd90f35693c171f792eec1f2e9537c693d5895136ca87561e63dfcfc8555fa62c4b4cfed043115cbdc640f56c508586b064165b3b04766bb80ccb
def sps0D_3_13 := u0DChunkGo 195 2 0x83dc71c11e1fa611a4df2d13be93579fca9625daa23b418c9e359e4cfd0f5430fcbf6ef72ee34c0f59625033aa16385fedb8d4a51f488d33186dd688e775a93c9ff
def sps0D_3_14 := u0DChunkGo 219 3 0x2b08b5550c0a7c4a0d08bd496f81fb94198e879a0cfc58c5fa1d16cf5d3aacaf89619b2673285b25bcc21fa119dc961654c28dc8ea3432170e250a67e8f55111ce9533c1d75b5109e2ebfd4e0b462bfa84476f55e11b24d
def sps0D_3_15 := u0DChunkGo 255 4 0x2130fbe9354bdc7594ad38e88896b0366ffd33779cb027c1157e7a9533de8ffb7dad1e7b2b05fb5d2b7a3d48c86bf8dfb8624a52f656cb37d3d0ca5c6a54043d3d93bae7f6b0910cf42bd72066bb8d5ce5e5
def sps0D_3_16 := u0DChunkGo 303 5 0x8482c4e4961096bf3d3f153d24d7a4d8c615fc287779def4e41c618c2a6ab56438ef0bbe4f7e15ac054b0b72d0b6c03d9d0003537458c6fe8551f98f5b8f35c2a8a37d5166b870cf5d4283c66702edeb
def sps0D_3_17 := u0DChunkGo 363 10 0x40a84b3e5b4715191c5f73090ca84ebd8ec87affabadadec5a237ad5ebf02ea4f9f5d92e1c9c67ae17e48f3531272b7d04263846899a068d6c8e1f99ee6e6a4d0db966d11cb3
def sps0DM_3 := sps0D_3_0 ++ sps0D_3_1 ++ sps0D_3_2 ++ sps0D_3_3 ++ sps0D_3_4 ++ sps0D_3_5 ++ sps0D_3_6 ++ sps0D_3_7 ++ sps0D_3_8 ++ sps0D_3_9 ++ sps0D_3_10 ++ sps0D_3_11 ++ sps0D_3_12 ++ sps0D_3_13 ++ sps0D_3_14 ++ sps0D_3_15 ++ sps0D_3_16 ++ sps0D_3_17
def finTU_4_0 := [mkFTU 1 0 4 0x12e657846f0f,mkFTU 1 10 4 0xc3ccb84454bf65c2f018c1bee6a2e7bd3efea5f018075838,mkFTU 1 11 4 0x5f27cabb11e7ee293849055cad83a72bedf00628e6a0d41288d3,mkFTU 1 12 4 0xe26a154d9e0709be9d6ee458f155d7234167b8dc4de2a767959d1640]
def finTU_4_1 := [mkFTU 1 13 4 0x686ea153982b990c7ff022e3a13fb062aa719461d51d6c1b2c67a164dc735,mkFTU 1 14 4 0x1b38e947656fe50649b20b7f185eaeffa9dbef0de43cb83a2dde10718f13f755d,mkFTU 1 15 4 0x1bc211daab534439144ad501fffcebdbd9bcd8d8aa17801fab91c052baae4a3047e9d8,mkFTU 1 16 4 0x2021b58f5aeb7d90a16b82b7dcfa091a4b162ac76b847a2aec417d5d8d53d8b6f38f18b938]
def finTU_4_2 := [mkFTU 1 17 4 0x1c5f3bbcd8a373de5c7f92b30f27eb38aa38cede5e0521bd6c5ecec2a0e8c16f6993d820e5b77a0,mkFTU 1 18 4 0x1120a6d5023c4f9782c8fe45692bc5888d1467bb9f01bad47259a5df630a815fbfee0044c1e44e384abe,mkFTU 1 19 4 0x3e56a0a6ccfb0a6ad913ac3b984e4d7d13e2f93d845fc93772c675e03565953c1863c624b494db684099ac5f,mkFTU 1 1 4 0x1a2d25eef31f03f]
def finTU_4_3 := [mkFTU 1 20 4 0x179c43f4e8bf7fae86c1b8ccdd0c143821d76540db6f15f5fcd0b18e3e2c3a3b3218243b9df00874775df116aeca3,mkFTU 1 22 4 0x85b268702dfd2bb54c908ce550cd7a35180ff29e6403990f3173e9d1e0807288608da146170aed86edd50008eedf612b298e09,mkFTU 1 23 4 0x4c0727961f3c17bc09786cd0d3ad8a81850efe96dded3dcdea594e79ecf127f150be67e7b08e27050644ba954913961bf3ce1612e48]
def finTU_4_4 := [mkFTU 1 24 4 0x1790243909c244a317781570f5902bd06aa839908966b89709866d02a211ea34901789e184bf8cc34d4866441754900c08988b329576fef3,mkFTU 1 26 4 0xfafb4e0762f5cc238b5b62432bcc8cbba10a911e83068744b189580c84ec5c67575ae9398f907699909de1531058ce6b8246ceab5c78a25798c76fe21]
def finTU_4_5 := [mkFTU 1 27 4 0xc6dc719e16cd3aad4e8908477eba772f683562dedd75978646f079db25c970da1840dac710bd6adaa0b81f3a1943b9d3822d42984b9708153189a033889c27,mkFTU 1 28 4 0x106ebd49b3a141749dfa213fcab96c406a5bdd24d1c08ef4fd843aef17ae3bc001d086d647ddb4b02c77eef917f6dbd4062a1268c0c853193721f574f9b1e882c4cb,mkFTU 1 2 4 0x2ec73740633dbc6191]
def finTU_4_6 := [mkFTU 1 30 4 0x1d659edbb4f27f8de01ee10f718ab1d3ad04f0d8c2142a8af40f0aec60444b27ee2e84569b431dccf4e0e313183968425ae246ec68a1c198780aead00b184f33e72cb43d8012b1,mkFTU 1 32 4 0x633a7e38f2d7b01b7c8f42cd829ad19d2314cd7860908b30adadfe03335de9b677fbd885e4c73f0f844f1db38e561a75119826ad71eaefe7bc4c41e4fce7a8c36f48e54a6e2958062694314]
def finTU_4_7 := [mkFTU 1 34 4 0x3a7d0892b01f3804d48664087bd48a1a97443af3ede04970523fecb85218ccaf83d1baff0d2fb4f803d8c8c798a089f9bf447a50d165932922ca9b4533446c63fdeb184fc3c76dd501f3a8f394dcfb32c5,mkFTU 1 35 4 0x2cf375491c9eeec6371bf4a741f30a5b223856ca1e77198e01612a7c400e4cb37c15ad3aea46ff89b86147d270e000c0b620dc17a67d0dcebcd45c2daaff4cb4469b18340398aa0d84b907310c14c83efc0886,mkFTU 1 3 4 0x3a79e87da150ebc183c1d]
def finTU_4_8 := [mkFTU 1 40 4 0x3c12c9127522b4584b7b7c542267e3dc30f26782e284471e699f3e30c1564becb42a2135d5212a1b16d18178c50ba4fbfbf6ed56cbe5f086ef68b1aa90f24a758922aca5b97e7f4867e1787b0f2d35bc5ae628995a4a388fa379f0506a53e2d5a]
def finTU_4_9 := [mkFTU 1 46 4 0x4c840deab5d7802e65cd3d9a025779153deaed43880565faf9b77135c01c2e7205ef44e993cad959c4ccef61771f4fe1b8d1d07bb889d261eb320deff00a0a4bb186ec8057f9761c6a4f2ca5f99e68eac585d3d8277752a7342ccfc12bc961ffc3a7a0c090efdfc6c506715df3cba847b]
def finTU_4_10 := [mkFTU 1 52 4 0x27c46b8ed6b98fa292ee2a845155f12e44c0f003379255626db7eb6b3811c99181f867b6129dea5fd61a6ad9ac3c51ba756d4c30637ecea41c7e7baa6d08bb67c09fc1d6531c433ce7fe26bf16c42e40ee47864de3b6fb2e8e1957bf5fbfd2dd7cb7f0a86315b65383922b0753a22c83bf308977a2e6e966ede33096faca6af8c63]
def finTU_4_11 := [mkFTU 1 58 4 0x213ace5ff4aba834a441a11c4932316a9ed49227e21fd1fd2395c7e9dbc4b29c6745d6fb715cd13888ef95521637ece5b57d6dcf52686d6da2498f1a1b428599433b089cf819dff58e4cef4cc774193f4e9c01d49db926513d3f374e6f65e8a7d55ed4a8b8b2d67746016600517033c5924e3c67cc443969529d6265f773884c795b93923ff86c4ff82f05b9cec89f44ab0bb]
def finTU_4_12 := [mkFTU 1 7 4 0x95de1ed92b143794e50f223c232791d085f5,mkFTU 1 8 4 0x4b28130d6af78095dda061b32a27df5b6b9721af,mkFTU 1 9 4 0x9efd600bec6834c769f5713b11b23cce78fd2c04c74a,mkFTU 2 0 4 0x20bab115a5da633d]
def finTU_4_13 := [mkFTU 2 10 4 0x62b1532aaf80ddb156fa2f8f0672002aad2f5d9d354741c3017e5,mkFTU 2 11 4 0x3c316de462bc443ace82059246d2fe953a2184fcc4ac1e57863c61b921,mkFTU 2 12 4 0x810930fea33969cd1f808e4da88954448e63c2f7135e911c80e4f9261a92f9,mkFTU 2 13 4 0x3199d89ad7d765e2d497ba1c586d5e7c8c0ee81f6582363599580e1aa2a41e641cb]
def finTU_4_14 := [mkFTU 2 14 4 0x3d0babce1807640b5c6d5f669e629aee288f779ed8e1f0ac51c78f3edb990229d70b947,mkFTU 2 15 4 0x27b09f1515f56ff874ff190c0b99b9633cc53a8f3455ce2b5316c522880e011710b821db9ba7,mkFTU 2 16 4 0xadf287b11e93f0e713318daf2a3c3c6d19f5d4f04d6e2ba5e75834fa55f344eb27b094b6e8d4b0c6,mkFTU 2 17 4 0x200eec9481f31d25d426676762373540182b7e6c9408e9219b933f855a65256fe1f40980eee73905d1c5a]
def finTU_4_15 := [mkFTU 2 18 4 0x3e2ec4e7a8870f315a1a9f97abb2dc76d2e777d705f79d0bde2b58d8059f313c450ebccef1f4a5d9ce4815042,mkFTU 2 19 4 0x82bd6183e47adb1a91f4ad3851d812fe117559464f1861967ce4a0f29b583da1d60a98e08b572175ff6274f2176880,mkFTU 2 1 4 0x4fdb4733048dde431d2,mkFTU 2 20 4 0x5175a2bb0574e2cc5a6e346d345aab9a1b680e94ba00f2f7ba78fdce0fdeb31f63f64881de959a9ad6762ed23a66f008a05]
def finTU_4_16 := [mkFTU 2 22 4 0x21e458d279ae0ce5955c84ba87876dcd3120baf79a8f0757a9bf95f656552d140120cc7e2750c1b0781a239f70f37115300409dcf9d74,mkFTU 2 25 4 0xa6e782e7e21edb04ac2ceab52c8254d8ec564c28d5d89a3b9c775f3a509c01d432a7ff7ff1dc6137745ec5f4051f85927ffd27e50425a5ce1b625ea1d5d]
def finTU_4_17 := [mkFTU 2 26 4 0xaf0885091f3005adcc1dda5f5d39c08819c54d692808a03dd8112d2b39bb6771d6aefaff3a149104c583985f90c2e370fc6cf185cf943f0cafbbbcbb300613e6,mkFTU 2 2 4 0x14cc24cb8698b3a05543eea]
def finTU_4_18 := [mkFTU 2 31 4 0x106ea63dc8d69c43474d82cd766beb15f1c84da9f2216508966b06abe88bc35a9bb9a1299c4a8b30abede919bdd00673429254c05b4c322c819ed127b5ea4556ff7d6d9c98297dc3f07d1dc866,mkFTU 2 32 4 0x1460108bb463bb78f2f686a7b03da12dec943dd94b7396dc018dbe5edf636c572fa4df3ae832f634a3931c4eb12ca355077635aec88128bf48aefe8074ac8e87e55d482dddd3e1a36740799e29c0351]
def finTU_4_19 := [mkFTU 2 38 4 0x4b0a3cb23fe99d013c1128d23e47a598c222794c0e7b008e504cb3636c98866ba972a45d8372eed9b1e399e1605ccc8aa507a2f308ad20df7d88ca33120eb3fa5d5e7db29d98fd0557e78f34e843d328ee99de47f316ec7fd26ce081d0e9f9]
def finTU_4_20 := [mkFTU 2 3 4 0x3e5a64b587d18b9774d66ba126,mkFTU 2 4 4 0x22395bf24c5c1e21eb8fc07b996d72,mkFTU 2 5 4 0x1e6f79089c31ed46d401c367b801797c2,mkFTU 2 6 4 0x15e0e0725c8f73e979567c9f6b1beb911f355e]
def finTU_4_21 := [mkFTU 2 9 4 0xb9a529e0d94a6ffd14824265f3efa6c4eb85ebeef0a2e725b]
def finTU_4_22 := [mkFTU 1 40 16 0x46cc6ca5299b27edf7cf5268b7a39302c571de9b6c641b27374e05198b164ecd4ecce04e786361f341c9c3acf21ee5e7b60ae4b9cb83e60c03464e59d667d3a745823c2c1cc64ec31cbe51224591f44517980117f083c07e05533eab437f65916ab3b24751e6d43fce63c03c6b9bac71c3fc2731135403268a9ac881c0b440c9847326b44adb07f7be96d8b96]
def finTU_4_23 := [mkFTU 1 46 16 0x99873977181314390ec6800f72f7a30e26dfcd8e91df2edafe3064cd5af233dd12d52f557a9ad5088e17714c19dba4d5bbe7fd16f5eb6bc36d1fb0949d3feb37b38b2a66657e6b79143f0836df15a9661e2d280727cfc5f5438d74a8ce812a71ccc46d89b7c60adc45d1a30ac7f65f12a844b1f2ea5d8924e613b6bffaec981683c3d1f5047d69145daca9dff7963fa67bf74fb63f934d76c152b284b82]
def finTU_4_24 := [mkFTU 1 1 28 0x433a0fdfaafdd732dd3502370fb60530ca31c957e43ca574a5da6e8411c911c0e20ce8ce3d90cddf93254e37d77e07dad17a39e839aa5ac750b6fbf8a921aa3d88fdca6ee45c7ff2255979a7a1ffe]
def finTU_4_25 := [mkFTU 1 58 28 0x47b393214b7c803587671ded619f4995609805c4d18bfe821a9f91acc46a017d23ca8a1531cf1d881fa0445ef42d9b384cf8ac6aa14d446db545443627972558103fbca3825ede4c4b720ab1e57e269a87e795ab0406671db0e65d3b09316095133c28849b78e942ca4954a797a21a7e178e6bfc1a18d9b68b4be7b15765f31d198789c8d5487062325f2d6f947b711ccefa6b47cd7c113957fc33184ed622e2a940b80d458a849c57fb5719eadd3fa110c836f0cab4000443748f193339882fd2d458b69d9431b04802a19f6e41cc03656a4896677f45aed304b6f9260d04718df34f606905f940358e8752c65858fc90]
def finTUM_4 := finTU_4_0 ++ finTU_4_1 ++ finTU_4_2 ++ finTU_4_3 ++ finTU_4_4 ++ finTU_4_5 ++ finTU_4_6 ++ finTU_4_7 ++ finTU_4_8 ++ finTU_4_9 ++ finTU_4_10 ++ finTU_4_11 ++ finTU_4_12 ++ finTU_4_13 ++ finTU_4_14 ++ finTU_4_15 ++ finTU_4_16 ++ finTU_4_17 ++ finTU_4_18 ++ finTU_4_19 ++ finTU_4_20 ++ finTU_4_21 ++ finTU_4_22 ++ finTU_4_23 ++ finTU_4_24 ++ finTU_4_25
def sps0D_4_0 := u0DChunkGo 4 1 0xd61eb32f4fba1
def sps0D_4_1 := u0DChunkGo 16 1 0x20d92ddd86fba12f64ec161793dbfebb6b4288bc798e996263970ee44bf4f43f4867aace57fa044332cf5d8a5403f694e6b97f0079818ba9b066f06b46ed7eda1150940e97d16579a8f32f1ae5a46de6e49a5818967db3829d5d5ca74be9da076c3e70f8796c80b43ec5be11c2a19cc49b521fad95ec1
def sps0D_4_2 := u0DChunkGo 28 1 0x81d98650a37ac546269d3c7ecbf0c7796da0e312136c49ac781fa145ecdd1e8636c28b4b0e1e5d8927ca581866667f8b7c6e85e87871656778fdc0878cfca7f72936bfe845c27b065238eb1ef3e68c60484a6780f
def sps0D_4_3 := u0DChunkGo 40 1 0x1c8a5d68847ffc183729872785853e02573f1e227f082c4572df9b0a647515a35b7521b7c20ac50d08a112645f1ed705338e2a96725a1db0a80ef03b86ce000c43f21228699835536bee2e743d2d7bb5f1
def sps0D_4_4 := u0DChunkGo 52 1 0xb63bf1a74612bca38f5a55efa73a5864394bc4baa3d4025ab8831ae167507e6ea7862266a1d84d5d9ef69dd7e0abb7ba0a79ed539c20b318734e877844f5d3125251d2e7e4003d381f8f3681869
def sps0D_4_5 := u0DChunkGo 64 1 0x133dc09b4d05465cbf0ef7ba669d29141be1df4f24089c18af09cd2b33e5ddca1073004dca91a15b0453925
def sps0D_4_6 := u0DChunkGo 76 2 0x7a36f943be8cfdefb10a27ba0aceb2fc011844eeb4788e0e5e932f066b0fb976dc58f73af14e9c7d1e1b94d74092f821b154ea41abb27dd0b0041849ec49398b5f1bd416545245e9ab7c00c6d209e99db7
def sps0D_4_7 := u0DChunkGo 100 7 0x120db7bc5b0622260a4fdb8328570c32b694b96aae948c8c3d3d830ae14a0baedba1000462b95e9f5766bcadf83010c59bbe7f1686938b87ce5c48564b5f41f3c919ec402c8852dab8b2105637e7daffb98b360eee174845ac4385766d79
def sps0D_4_8 := u0DChunkGo 184 12 0xaa40fdf86e7d12922df12b524ee842c1864d023fd410ab6e965ea051870d911e0e13072abaee81
def sps0DM_4 := sps0D_4_0 ++ sps0D_4_1 ++ sps0D_4_2 ++ sps0D_4_3 ++ sps0D_4_4 ++ sps0D_4_5 ++ sps0D_4_6 ++ sps0D_4_7 ++ sps0D_4_8
def finTU_6_0 := [mkFTU 1 0 6 0x7742cb13f06ea9b983c8,mkFTU 1 10 6 0x7a39e6fb3eb011a4762bb8d3c3ed1369048e33d69b03de1b14d1a2c0eef,mkFTU 1 11 6 0x3af12baca1dd848a21812cdd9bf905b9b0f45d6df399c1c071369d3f9e9b9a4a,mkFTU 1 12 6 0xec36b1a7ad11481b6d4cd48dfb3291befea4702323eb741d28703d79810dcacb1e90]
def finTU_6_1 := [mkFTU 1 13 6 0x3e5375e0b1948e52d47e590a995c3ff2cf3887a54cd8da1a2da839586df42dd9316f24818,mkFTU 1 15 6 0x3eb3b2d5dce8b186416a7b17166e92e27871e3a86d0cb7d6c170a873fc70f95ff42c4c9264c1ec381b,mkFTU 1 16 6 0x9fe3f2d659d1207a478121e49e00a64dd6224b3ea537ddd94ad9960d1baca2cc4e140acb63613336994322,mkFTU 1 17 6 0x12a342d337aa50aecbaed7619e478afab76593c74316f512c3ae9e8ec4b2dc312d2ecf51862171dd7cb0b1c5966]
def finTU_6_2 := [mkFTU 1 18 6 0x48df2eed94ce53a0e8c1c6bda7a0c7839e6475b80e28022e83694dff929e0723ad4d16730c2d8649614786d4f2e9ebc4,mkFTU 1 1 6 0x1a067808cfc954082e4ee4d2]
def finTU_6_3 := [mkFTU 1 20 6 0xd5cfe487071c5940b7ea5a5c80f3bb15e971e476758673c36486c294d796c397d83b59cab9865a6c26a9188ab0bebabf42202e3ec,mkFTU 1 21 6 0x1ba98b31645e8217b655a49a0c882190b5ed3c4ac1b59e4dd25997a3b4315619d815bfc4f905757f7f0c35b00183afb0d99ab25223610b]
def finTU_6_4 := [mkFTU 1 22 6 0x7938881db9e17810e747adb2272d8b6ad1953fb7efd67e8da9c903a4147529132bcf83aac06f947ca1b6a00e8e1915a27a38f7074bbb1d83985,mkFTU 1 24 6 0x3fae73ed6a8fad724248a03d83b5074f22e90a0014c77e459e5bf78c89b5de334adf270973c1823007786620eaae8af4451aaa14eceada7d8a3b31a15e1d6]
def finTU_6_5 := [mkFTU 1 25 6 0x40e7d70238eee904d290cd20880860c6171aff8bd440cd5a519b08c61fdc2cdb83c5f275e0959e22f002f39ed2de45bbbed359d19f7d9c260b63d228d5c4b45390,mkFTU 1 26 6 0x31523e1ca55a8ecc4ac8015c08ac38aaa94aec9bdd61f8fc548d7e8d8a209a20504d5df380d006984d4e04f3c454ba3de48872e640c9831007aa29edf45c21391759a77]
def finTU_6_6 := [mkFTU 1 28 6 0x1670e276e6984cd627968b0fdab03e72955b9e58177a533c6fbac08fbfb6be359496c2b13ab9371429b91c54735460c392ce2b81ea05c767491075f52f9a8de9aff29027aaf0e2e29,mkFTU 1 2 6 0x4b1dd1f52636fa62447cf3644e6]
def finTU_6_7 := [mkFTU 1 30 6 0x80822dcedddb5d093b1107023f8ca26711dd80e38e3ed29d9dcc479665dc2074dc9fbe0d77907f77fd676ff3761bdf0c9d2d4553e39f5ca449fb2030af1e9a9db207f1c679e64bd1b382c1746c,mkFTU 1 32 6 0x57c3ea2853e5e2b3e75bbd8fac0c04daff6668ff393277c7158b8545e9d2a5f13c9dfbf79d36dd4a45c90b3cde560233f51a6e8d582e12de712699fe210ed427a69249699bbb96885e363926cb493f194efc6]
def finTU_6_8 := [mkFTU 1 33 6 0x6a17384c46be3cd18f5b19913f86d8f22047f6b989403342bd7c9d132f7e8566442962e82062c8e9a050b9a76098e6a8ef8c9c441ff930a9874fe507c5dc97add6d664ec7f3cd969ef454338417c8a4a17005c0e2]
def finTU_6_9 := [mkFTU 1 38 6 0x5531a3b068c0ade6233b375caadb91404aedcc532382b45c32b6bf5cb4e2129c3fc4fdc71ee7849ce11ae4b236d7d8b98042a7911e6450c5c71f8538c53e27f340e98d26c8a11d40dc32f54451ba2410115c3681101315718a661132f5c57a96b648d]
def finTU_6_10 := [mkFTU 1 3 6 0x19c8506f99b06fda3f481a7502a2c29]
def finTU_6_11 := [mkFTU 1 44 6 0x85a42fd687d926ab9a8865f406f5b0faf60730943ce0efccba0dcdb673d3c8fb707daaaac80191394450900a302ecdd29262c4180777c6d9ae614d632f7fe86e9fb2e8f004224f0ec89ab39362044e0aba3e62992af466d693af9e1232393b5822c2bdde59936aa93f3fb2b4fc18aa10e5cb2]
def finTU_6_12 := [mkFTU 1 50 6 0x896d680fd6b0038f8f0a94a12979c5b6060ecee69a1b0069724d98cbdbe7ae50aea8e3a6844ea82f8890ecfc303acf81de28a4726c2f7db89785db2274f71a8a8c59feabf28b35ac3d42531649bef5e71bba83f9dc7f08dded900b771cbd0c077df0a530477595e713642ae4e6d55c9eabe5d969a367213d98203e7208c508733d59f9]
def finTU_6_13 := [mkFTU 1 56 6 0xa2bb6724e70e720543ca2341cc4b1e78b3a104b21b917b0e2e4713248de1dba75caddca5c83ba9cdffeef2300523c9897821c056bfbe5b72e33f1625cae9a4016027a6d6b184ff6f4c3657be694c29574b519f13430f3e37ea962732d616629cd3077723bc75ca61a0b1710fefb10e749d342ff8de19107484fb6a12a8f11bfd1410dd3204ddbfe48e1755ec95afd1dbb20ef8f8]
def finTU_6_14 := [mkFTU 2 0 6 0x2da8ebd6dd686810ac36df9ef,mkFTU 2 11 6 0x1dde6d4e5539d09d25c1e6cba0d5c918f9b6df6fbfad04e4b7ca6cec3cca994c120716,mkFTU 2 12 6 0x3bf70234577852ec076573fd61615dd7129b12d241647776cb54fae08ab80f5ec044375c2d,mkFTU 2 13 6 0x2541c0aed71b10de3c317a99fe6eb258cc0679af96c36e78fe3020189b805f20d67a848b77cb521]
def finTU_6_15 := [mkFTU 2 15 6 0x26901d6b90235fd6c2d6b83fd483cbef2ba4984cefde88ac402b048aacde9befc0d1dbcb7f5d11e06ed14cc1,mkFTU 2 16 6 0x1d30c9b8f441eece17ec2d0799c5d5a2bbc623688a7f8638020b45d0d64e0ba87f0be2a8826c13fcf24d8e02b2a6a,mkFTU 2 17 6 0xfd8ded1d6f37c92bb2490c5ddc5c92ddbed22785236b4e6a8569065d8ba265fc027153f8e29561e979fe788cce2dd7de2,mkFTU 2 18 6 0x5cecee92b275fcbf0245ee4c235f14dcc3a6dda2404f66ebb44f39549f72df48763231180c08385dc6536e50b02c83399ec2f5]
def finTU_6_16 := [mkFTU 2 20 6 0x2cd38617ba944903fb5dff0bfb13ecacd4c555027f02a5899afcdd3271cc29bfb12362c4c4cf4c2dfcc972c10c19aec1bd5cf34cb4946f72,mkFTU 2 23 6 0x159b5a9d7c6a181c036fb3563ed0d6e3318cba9cb7fa93a4717807bcda76d98d4e2a8e82fc763d3bd4eccabe1bc19267d8b628f04ac245be8ad93823c0bcd64]
def finTU_6_17 := [mkFTU 2 24 6 0xab9835234c8b8f13b36d86768e11ba1fc089ea0295e957f1bc5822e0d9d2b03ab3e9e3424ca9e3efc2b9d4dcc46a32c0694c512e715f0710bb16347a141f3df8a81,mkFTU 2 29 6 0x1396c7246b7a6baae4844b04e0845c1c53d1896e4cf8df7c52bd890e49c30a94092a3bff00bb26aa72dc19297facba314a45e812c259d306f6f97a3ea7a6608b1ddb56a8f16fa41b9273a48046715,mkFTU 2 2 6 0xda5d05a13e304c59c841c4b4817e28bf]
def finTU_6_18 := [mkFTU 2 30 6 0x459c7a3b628370e814da8e69dd5a80fedb0b94f5d55a37ad498b1ff09611e0e87e79943d53c22a0a2d063ea945361946e3959dc64635c5ab5b06c1c38d89b8469ce841a7acde4dcbbd85b904b5e742b21a]
def finTU_6_19 := [mkFTU 2 36 6 0xee5d579ffd6c2a4ffb9730b65fad0c5f163f878bbc4d4e9a5ec6a4a0ed8d69a59db4f9bdef1d42a5a1c9e46e605de2ffab245e38f2c6191a88e594ca56ed8106b463639aaccd3762cfd6f2bab634a55286847f58d6dc3146be7fd0c42c7075c90]
def finTU_6_20 := [mkFTU 2 3 6 0x160a63037e1f9ea98686fe15894a438ec0eb,mkFTU 2 4 6 0x7f65a6cb1bb5b51b08f3794d47680aaddd088b39,mkFTU 2 6 6 0x2c7ec96620f5946a82893ba75e583bd8ea7c770da22ece70,mkFTU 2 9 6 0x554048a683be692956707279cfd7a756d426eb08360f5c2a7a67037c6617d]
def finTU_6_21 := [mkFTU 1 1 18 0xa9049fda80acae08c1f6778c78832a882a384339294c878af95c03412efbf72032fad2389fdd478a1cefa563fb9]
def finTU_6_22 := [mkFTU 1 38 18 0x4551a0fc1f6839579d322ec3a9b8f824b79169910d03feac28e52b7db4e9dbfc647b1583656ee13ad8568de23c9de833562dd2628761de2cddda0f097be8f2050bb4c012d6958431e4411f5fbae3d5d894e74d5d5a12f5dfec88e85a47ac796aadf3478f485c67fd46408d9be34c4e2bf9dbad9d8d281531b649b55df067b433feaac5d5cd0d1f8a4e7e5426bc80c]
def finTU_6_23 := [mkFTU 1 44 18 0x86fe5fe6ebc3a12898f33e5b926176f545a6d73f6f120bcd74004009ce1e14e6c0458acb62790eedb0ca222f1da5ecbd67fc5ed295739ca3e065d78bf779f63e858bc235ab9430c36a76016a0baad5ad9984cfa319400b3cb8bf3aafa573253ffb80c78c15d120bb14fe67cb364bfc0cc7def00eabf146e0459ecce13ebe41c6af8898f6f1ff415fd0a9e60a944a0335c8e327e46be43c30cebcfebce63fa22]
def finTUM_6 := finTU_6_0 ++ finTU_6_1 ++ finTU_6_2 ++ finTU_6_3 ++ finTU_6_4 ++ finTU_6_5 ++ finTU_6_6 ++ finTU_6_7 ++ finTU_6_8 ++ finTU_6_9 ++ finTU_6_10 ++ finTU_6_11 ++ finTU_6_12 ++ finTU_6_13 ++ finTU_6_14 ++ finTU_6_15 ++ finTU_6_16 ++ finTU_6_17 ++ finTU_6_18 ++ finTU_6_19 ++ finTU_6_20 ++ finTU_6_21 ++ finTU_6_22 ++ finTU_6_23
def sps0D_6_0 := u0DChunkGo 6 1 0xc2cdeb903ddb79b2c0dedbf591c74c41bafc0ad039f38ca655b5026358b0390d9d2b
def sps0D_6_1 := u0DChunkGo 18 1 0x1028f81a248ab6128000efa8fb6791c78841d4744ad55f6cd9b7eb63aa06672fd3c18a84568d1c80b29d4f6dd746c28267563360fb6e17a99d4307f235c9d9d2a983d36b593c830ad212b92b933302f87c67c6a442667067ac61653fb044fbe3040b43e26f15c1
def sps0D_6_2 := u0DChunkGo 30 1 0x3d7999e8eb1e8d9e258812d193662aa6a2dc05fbdbaade6c9497722268c25c5871e4e5ee1dfc7cac73e4bfc87422afd764e9ea06ee5df57d9fe8d08e8a4045effd9299c0089e757694ae550725
def sps0D_6_3 := u0DChunkGo 42 1 0xaf7ae7c06a30e4ffa09ddc877d83fe7d44d9e267ac9e50303717e91c5b4b7b8777b493a657c029a85e6d43ebd6ab72507703973d
def sps0D_6_4 := u0DChunkGo 54 2 0x10f3c45de3a5c381c9617640a2f664736f6ab273d960366370e9a29161147a2f24b80075f17d4d241171599e288ab8cc60d017396bb547b65fb6b59589d6ec20181e38c99a749e7d78b8c8a0122417
def sps0D_6_5 := u0DChunkGo 78 4 0x2294483d98ae49f3753152a72204b751a23bbaa8d5849b0f67d6e518cc6d6e8a188a14f4e1a9b094a23cb15b30d0bf6ed0caef27fc5
def sps0DM_6 := sps0D_6_0 ++ sps0D_6_1 ++ sps0D_6_2 ++ sps0D_6_3 ++ sps0D_6_4 ++ sps0D_6_5
def finTU_8_0 := [mkFTU 1 0 8 0x2e3aca37c66a965a7a53dad38a8b09,mkFTU 1 12 8 0x12185d4ca7503d13ad4ff87ef0ce5e8a77de5701b9992f2fa9220be8f790ed6d5abf67b2150e65c2f,mkFTU 1 16 8 0x1c49e834882a0017d45d38e13d20d771cba25fd208b1d8524948ca3806a676a4f8f0bace50afee8bc5bf11dd568990c4c25]
def finTU_8_1 := [mkFTU 1 18 8 0x1f6129ca49debb257063f553c152711b6f454018464b76275f736cbfed2a580669af92884330d08c854040d8eac76657d19130175a4ed,mkFTU 1 19 8 0x15a74c139de713ad2fc5e37689e9b151c889d26d365ac00ed7ea8f8e8460fb720e01d189e3364e8ef8dc8dcbd88f11ab0f4c0ae5b40c0580f5]
def finTU_8_2 := [mkFTU 1 22 8 0x7d6a794a3517482bfb8b11e2f1b556f76d4decb93767bd98f3be17989196a66d32b79dfc2ce692711041a2482f7dc46aac9a4e04d9747d0949fbb9b12f6e3654,mkFTU 1 23 8 0x5e0915b6b4107a6314f9f8eaecbc8e1bd57e4908d4a2a8c4991c5771aab255a47de992727d4b31507ce1b1750a4ac36abc6733c7084df6d4b46245c09f419bba113df]
def finTU_8_3 := [mkFTU 1 24 8 0xa2ffe32ceecda8f059339e069c00cf61ab79b6cfc246b40736b1fd5d21652398a0064f1dc67887a35d47ed395b0cb59d7b5276474391624d0e3d596fbc94a918429b8d88f8,mkFTU 1 26 8 0xdad3c2a35dca5292f50dd0e949a36f480d2b594f561af30fba75c19c63921de94229aab75211f07435959f4554d59218832392d563d59d5df71566e27fd204e2456e520c291c7101f559]
def finTU_8_4 := [mkFTU 1 28 8 0x1b1062999efec69a6af3a1c1deb71571ce71a8adb1e77b726e001faf6c27fc2f12d4a1cff216a42f59b53b7140b7891d71f90355c8f4aaed874a808a8be1566daeae9e62a8215c142d50dd54b65062b]
def finTU_8_5 := [mkFTU 1 30 8 0x1d6002df2d599484eff013515ae8ccdac8d05bc3beebd49731459910f4f063f5a61846126060c083616da17869fe11999fea76bf849823f1b5c65d80425a1b241540b622c1ac34e2307f28d0e589c9b53e6b4013]
def finTU_8_6 := [mkFTU 1 31 8 0x6a111a20b01b89860c321ba95d57fc14be467adaa408bf3841268379b2803039591d6de52659f41e714fa1e6fcac05ab79e7a278faf6c2d67f2541699c56769d654531a8c656d5af6dc6eafdd22b3b3fbe22554752ee5b]
def finTU_8_7 := [mkFTU 1 36 8 0x132275bcee4d8c831d08654de4613c13c46f66b124634498299d5cd76c583325f9c8f688b68cdc11e4dff54eea64fb97e8e2bd6c346acea00521e9d681aeafaf3fca0f52923556a5a07b6802996cb27024396e4378cb0b5b3541fbba8d85223b16852af4]
def finTU_8_8 := [mkFTU 1 42 8 0x1c3ed985a9be886127bb10a5409c6e956877d3d08221c61b04df48d9dbb0579415fb94ac38537b7342160dd8deed27d5dea6f8c727004ae83e827cf5cc1865e45fdf6c760ce406ad5dc1c2060dbca8a9c102f94a7ebd913960f5b00af676154168541c13f59408217e7f079439104a0b3a6ed42d3]
def finTU_8_9 := [mkFTU 1 48 8 0x13a1e1a4ace6737450ea6605b7ddc3a6af926001061b56ce89dc3641b4ddd0fa26435be9774ecd5febae2b13de7572004d2eed5b9d0098825aa0136e50e820686b89d422b47b98d16d8c69123a8c16206d4735d1d8784ec06cb4b48ec022591768803d3ae4e6a2646e2d606c1bbd6441f8d52dc01bc362e16a092109bff598c16732b248db]
def finTU_8_10 := [mkFTU 1 54 8 0x90762e5074837a3e40235ab56e792bc52214c51b8c557771883c5c2aee2cabbed60903752d009c1633cb6b6fa259d5e157f13c165aae494fb6f4575683faf77bab2b242eda01e24c95fbb25c1d72041bb972e7243001ae6a0510ea4d2d89a2c874bc84fd4851eb9359f242045f52fc70055603f371b0cd77749e6b1047c4b250a99bffdd6e046b8b9dcf736a61ff93509c867659f55a]
def finTU_8_11 := [mkFTU 2 0 8 0x32409169e6e1635f461cff2baa71657d98d,mkFTU 2 15 8 0x21efc3ea090ab74866806ba0ab5577c626ef48ef937eadd70bd6c19a61c56b20038d62dc8bfffefab0dd8f743d117242b80b8]
def finTU_8_12 := [mkFTU 2 16 8 0xed4d789835d2e4fd986564aed385776bb7905412f8b571baa2e33d48a20973e2cc561c81e6d981e669c57fe94adbc4ffd2bd24831,mkFTU 2 18 8 0x2aa4a19d0758b0bcace5559b3543eef0768bdca974055b30c5b69fcb74d81d4d0eb6ac05c7c17820f23a27b5241c7b5b50e907b40d2e32b0bb9]
def finTU_8_13 := [mkFTU 2 21 8 0x3a51357fc300503c117d9dceaa63fc0d173abf4a7fab914dff8f6673c042425195e39859de47818ef0bc325391cfa6419ab9767401c483a6b82103ee8b5253bab7,mkFTU 2 22 8 0x19ee5fd65bbcecf6897460253fa2424873a8feecb41779ca2c10da6cfa8af68c6631d406bf376d4f4833a5ee1724628327cde3819f057f3d4c3f3d36450a8d19c1b44df]
def finTU_8_14 := [mkFTU 2 27 8 0x831527806b2e6b49a2acc5204df614b9a7db323f2921024636c20a87a9fca44ddcc0f85a6603ad8edfcc1946dcbddb08dc50b897fc655b04bc4ba932caf93d41228093eed8279025eb01d5d01cea3a0,mkFTU 2 28 8 0xd33837b31191d0e312b247295a4ca20a449c85a8703c5b274fc438f1ffcd111aba3fa8fa00aa7ffda14946e1cfbf2cef740837b24cd0de25f5ceb33cfb52bc8cc33e4ed4e5b9d8032e2c2116fb9dc3df7d3d3,mkFTU 2 2 8 0x36843949627c88f000e33fede76220c261ccd974e11]
def finTU_8_15 := [mkFTU 2 34 8 0x50a1e2756287b617fba59116fb5cf4a91b536ca644577536f68ba4f8321db16e53e1fcd3843af29314c403aecd5d5198a9614d9fe098a62549580318c45870b6c44a75e4ed0865ea076f6571adbdf8d941b33611a588a9c188904c2eb373afb2c4dad]
def finTU_8_16 := [mkFTU 2 3 8 0x327320af00f4afb5c1059f29a135cb74738df286afe9168]
def finTU_8_17 := [mkFTU 1 54 20 0x1407e8bf0d281586c970438b980c240707b471d0447c38106c8ecddf02476e638d1b9d49814e1b3a34f495b108c5750d4561355a92fcf9378de88b2e5c0148c32251a8a2fcaa681d0b397b02f4bbf30e10c130ed0155c51148a258a6452677914285632884208039149ff3bbed68ec552bd334f0072c3f7b0ad0276282a63ad1d1c589095c2f1937160609daf218ace7a7ed74f1deedfd2365fd7c84b5eae0fb148a70392eba8052b0442cda4a10a1ca7026327e524d678b4d33b7509ca8a959bb0a50b078]
def finTUM_8 := finTU_8_0 ++ finTU_8_1 ++ finTU_8_2 ++ finTU_8_3 ++ finTU_8_4 ++ finTU_8_5 ++ finTU_8_6 ++ finTU_8_7 ++ finTU_8_8 ++ finTU_8_9 ++ finTU_8_10 ++ finTU_8_11 ++ finTU_8_12 ++ finTU_8_13 ++ finTU_8_14 ++ finTU_8_15 ++ finTU_8_16 ++ finTU_8_17
def sps0D_8_0 := u0DChunkGo 8 1 0x30c8cbecddfb269e2fc9cb4a511f02cc516b5ec57e1b84ce81180597edc48a76e6579baf4ff917fd3ed86269a5a942b1d9f2804b4a50afc3eeeffe1aa48df05fddbab16c37035f83c7
def sps0D_8_1 := u0DChunkGo 20 1 0x1fb3777764e69df8c8a1f228c8a263c683b346084becd461b399989280ddafcf4a3f288683e28efe7e35ae0810021a16737169b6d3a82cb0eac0f15a1ce4da6738d40d19e64cdc30f89a35f8b2470857016c50e8062b59fd0cd2a3d1dc5714dae6e8605ff9d4f5736ad606fc170f63fab19591ae6c9d46f6244559446334d6f35172a85af
def sps0D_8_2 := u0DChunkGo 32 1 0x196618d5387f3043ed0168a5300e328b42d79af76795c8468a6742080ac165cbc9282de4470183c0234f1d784af4240fccb2807de75aed5a3589ac5e74edf74537654be3d0001f002074d4198c05ed99bdb9e90be68130bb824c8d59e9544eb3cc073abbd2d7241b3f2b642fa3285440f3aaf92c03087
def sps0D_8_3 := u0DChunkGo 44 1 0x1a4b14426d4de7b33ce974c842d8f1f01637d7e50a8763550bc452067f12cd954c9b82a917e265d7893d571fb381ba22ef8a3c4602c1973275a0d6389d82abe9a5ac296975930ce5d5a3793
def sps0D_8_4 := u0DChunkGo 56 1 0x46ddbce45d1afa2b8ea36f6f4706338a5094deddcc1f608dc1e9c9b22d1666f31ac6a41a065c9a8209ea87809eee218c1ceaab932e73ffa7eb4089b5d005f2551d57aa7c94712865e6e2d905fe4eebab831431f
def sps0D_8_5 := u0DChunkGo 68 1 0x664e6144f64bf2937f43cad018fdb7bfb49adc43cd89deb4a094ba36dd236b8f91dc3d202e618b56b6aa6a3180593f0eb7287a1785ee24aa3b900f2704c016bb07f29b2f7c501133d0e13e2da9a8e6f68f2827dca7a8a9d0232fb828029f9e05
def sps0D_8_6 := u0DChunkGo 80 1 0x1c5b008fadd9fd96b091de95746fe8e5b29c8fb3432a4310dd556254c426c74316d60e1d1e55f5552fba6a56ffbbbf8ca73a6309deb0f60f42444f6d71993c035789f069fb11155dbfda39cff6a3fa422f7cbbe72e7
def sps0D_8_7 := u0DChunkGo 92 1 0x17a9e8eecdfe6d11f15cc8f5db3f613c3d5dad2dc1b1b021c50ca142259fab50832f5bb1350de12926e8a021e6e29b014395593c36f486b4772ae7ac6c30b5d69e3f35f6e61f7cb67f47bed1
def sps0D_8_8 := u0DChunkGo 104 1 0x27ae73ff5651af684ed17338ecf0a34a55b740009fa3bfff8f86cc1c2abb10a5ce1daab2b57cfa4d7f9c8eabd98809b1a90c2d0603f2c772bc8bd2eb849d1
def sps0D_8_9 := u0DChunkGo 116 1 0xa82b7ff64f68b803a7fda41b83b84ada8914cbd22c0f4006c931925c2276a76db0a978ff464fc3142746e42b8e5b80840dbdc13068e0ff6505016b81
def sps0D_8_10 := u0DChunkGo 128 2 0x4205c228b7b3e7eaa29bff6a157e3633aaa2b554f91ea4b63a43cebe51f301897855e91f2f7d3e8376c508d67d164e305432558adb23c6e1d4adf34b422bfafc89b550bf9e29e45fa825591f20e5852befcc8e9
def sps0D_8_11 := u0DChunkGo 152 2 0x1ca159e6af40703d1a086872f0cad762cba31e382b25b18f1c04bea5f6e833fe4035371d0260360e6063625428a796bd181f1acee8140f2057f51c768c1c0bf37c379
def sps0D_8_12 := u0DChunkGo 176 4 0x553b581ae58b710fd4cfda1a6911662ca7e19bdfca03d447adac815ee8c3bf702be84f70e92459b85156d43d47309bb84204a3520b5355198774f7b63d7ea20c57bf246677
def sps0D_8_13 := u0DChunkGo 224 11 0x1056c57e1cb9d5ad7bcbd86e6e58bf230fdc6d2b00e32a46cdc7cac9805df68c56fbbc0b6c1b576dc19295160992b7ebd452661482375ce126f7913bb0e6cc0e1daee8cd8f39d60de5b587181a2d82a89d5e1277b61f4d2cc1c0bcf9ca2d4ad4521b5cd
def sps0D_8_14 := u0DChunkGo 368 1 0x818c8b2bf
def sps0DM_8 := sps0D_8_0 ++ sps0D_8_1 ++ sps0D_8_2 ++ sps0D_8_3 ++ sps0D_8_4 ++ sps0D_8_5 ++ sps0D_8_6 ++ sps0D_8_7 ++ sps0D_8_8 ++ sps0D_8_9 ++ sps0D_8_10 ++ sps0D_8_11 ++ sps0D_8_12 ++ sps0D_8_13 ++ sps0D_8_14
def finTU_10_0 := [mkFTU 1 16 10 0x3de0d26de05d577bea7b5e082185a65c1a66fbc818e06238e0bd3db593f6f22f6d078fabcd9c99ced78538846877d60425c5e4bd33835eb9,mkFTU 1 24 10 0x1b54121c45355dd58908f742c734d31ec2548d4802339dab98e63a85f2f65a42efac3c8b6ce9711a1958769cd131a4f37fb79d9bc9e4b5a4159968010e29ff6503f50d480684814bc8849cec]
def finTU_10_1 := [mkFTU 1 26 10 0x196b71186f0a2f2a59b92245b535612e7aec8861e9f7da36d0335297352f96b8e19cd744ff3a734120805cd8066b2c4a4b5052be13f4037fa2f6f3f34ea78e2c4800218d16689887f7250afd42afd884cc]
def finTU_10_2 := [mkFTU 1 28 10 0xda161f75ab2ae6100e51f626bcc6c16cbe6d8307cf9bc651b8a853b502d35e2747b7e327304d90eccfb4c9c298a2eb050e98eeec208cdd8a7a561c4eb825bdba2cb9b0374deac56904c11a9e5d803457e68f3dae5fbd]
def finTU_10_3 := [mkFTU 1 29 10 0x211fff3f985a7a4ab749f96a5495f6db83b4ed6ab6ae95db88128bf4fb621d8f10e7171008d4f6a469679f3d3e56dbdf64fe6b69cdbe5219cf783c25392961ebfab0ce2edb910500733097658fb999a2b17c57b7b6acdd85d0]
def finTU_10_4 := [mkFTU 1 30 10 0x3bcf1c36a50d3e01d9d176bae8ed23619e84cad742dbfc07ceee623dcbda180fc42f0629b4c99acc95aa0362e91d993837e76ffb3ceb73a9c4317e2c333a6c452069e3f6d7e87fdae0066777e17df9455fc49e9758def3daea38cdc]
def finTU_10_5 := [mkFTU 1 34 10 0x7597e29dd1a4a13548b1e24123e0d595b8d32fff1e5aa63686ed357b7aa6a77364f0bc5db42dbc43898b3e600b00985f35da4140fafbf17a48a4d1607fdfc4d6cfb6096dc0a6a1674337cb1657c2b5a12607554b39161c71b944f28d7ecc1f7b4d022a135c9e]
def finTU_10_6 := [mkFTU 1 40 10 0x2afffc567d6e8f70b8d8df86f884720e4182c2461910994a669c42d3ccd765451854d1bd96924e7630dc53354ad1ab0b20fd653c350e374ee1b8d4682a59a214a46c1a4a0215c4f8c28baab7e0cc06efb6b85bbde0158197512d44d0f5235a97b92cf0a508d941df2403fa492c0ff00b38732eee9697c]
def finTU_10_7 := [mkFTU 1 46 10 0x40f5270ce5681425bc48d7c26b82e6982351813e53c9fe01bbb103f23fd9f00302a98b8ddacf1e75b2ae6f94f0222d398ba6dfefae3e3626cb7c69d1b4c3c276c0c2f29418f186d4be5b25bcbd2e499164387f9b7c1bb2770510ed9e42bae9be31c18f2da722cf59c70f350fbf0473e1c9e700462cf725cc5478939a4a13127aed696e201bb3d8]
def finTU_10_8 := [mkFTU 1 52 10 0x17c5d77b77787675f490330fd41b985b15882a40d05fd3ef6719c7256f6be707e6bcea4ae0549144fa57a0c73aa23ce72a772a61843f36eaef45b600f4876d6924ba1a3a38d72b37aa84df60b57c0c1fe4909e6388ba6374fcd88c816bb02274ebd7501275c2e83ad2769308e090d4b32cbc7215787db688280d68647955c76864f6a2bce3234add5985a5cc40b463eaee4daa5b3a601a75]
def finTU_10_9 := [mkFTU 2 25 10 0x29d381c52ddca2efa08c649b20e3475755d32a04463f057435c369f00e206e80dbaf81e38a0bcec15c15c228817838e2320df199b7092ada65ffbadc672e4583e1064a777e0aab48ff0780d43b4e30947b94]
def finTU_10_10 := [mkFTU 2 26 10 0x4bcfdfc6de42162e75957f1c8fbde0a300e0278abceb61a9289973b850e556ada49eed9a98d3390d400603fea0ceaec5ea16c28bc05b1f1dd146a100facf7946ad4148b04570eb73005b44f414df16f71c5ddaebe]
def finTU_10_11 := [mkFTU 2 2 10 0x447843b2d6f6b5790d9e363d62063522409022d29fb1bad80bb6d1]
def finTU_10_12 := [mkFTU 2 32 10 0xe1fdf96976ff32dcd26639c1a13a87a6e4390073a9a242e517ada6f43cfcc15a4fd2d4ca757ffab8f5fca5390342c1a60d8d4c96b293fb0d7c3c04c5e47646764dc934e4f9e7e044d1ee48bfb5ce5c461e516f18121c78dd062812b4ee0685a03bed2cf4]
def finTU_10_13 := [mkFTU 2 3 10 0x555ff19feee6ae685374d2c6d36799e4d1c3260669ee8fd2f4c7c78329]
def finTU_10_14 := [mkFTU 1 52 22 0xcbb011e5df5604311ac8d5954e3f7c0e8caeef4b6e48ce566edbc7ec182f0f1e10330ee8b3ad1ef8735a562b975d8489d18f0c2e130f6c5ce78e86df87ef8890ed9fdb1d8e9323cec4f67b286fd04d7541b2608c224b73b891d360568b5ea2d5c18c409a1192f7dcd92dbdc80a20f36d0f8eb7afb7f329775f8bc901cd43ca5498f852cc6a0522158ba526fbc5c3dc51883814d391ff6e60ad7065af3003e69e475bf0c07406ca58b453fb9a1f73396685adc4422530854d25ceecb4a0e24ed2347f656143b80]
def finTUM_10 := finTU_10_0 ++ finTU_10_1 ++ finTU_10_2 ++ finTU_10_3 ++ finTU_10_4 ++ finTU_10_5 ++ finTU_10_6 ++ finTU_10_7 ++ finTU_10_8 ++ finTU_10_9 ++ finTU_10_10 ++ finTU_10_11 ++ finTU_10_12 ++ finTU_10_13 ++ finTU_10_14
def sps0D_10_0 := u0DChunkGo 10 1 0x6d2186ab8f6f632027be638b5341ca8342f3cf0aeef3b3ace48103d3111c9c5d86b881f4eaf78759d25a4f11684212a5721d582d98499c1891935dacfc4ef6a8984e54aebf5d54ba0431c4a09781f33
def sps0D_10_1 := u0DChunkGo 22 1 0x9d1416ec4a9e1a7744fd711870bb2ae8e00116d6b46dc7018601ccb8f1139019a587e078c1afb356bceb0acb42412b68e5b622eaa79378fb396dd3b0e0a4d51087fc9ef7564589bd8a47c193d9fc4e8d6267a501504e067754f7805bbfce004a48eb48cef1490318c1127f
def sps0D_10_2 := u0DChunkGo 34 1 0x102bf2df0d762315a3e0fe2fbc4dbb5956227e13a43fc57abedb13ab97d762f15c934b3303dc2ea045cb2afe88c596ceeb0c020dfd374cee70a39b8976864f
def sps0D_10_3 := u0DChunkGo 46 1 0x19efff4f27d629587a1fd964abaedf66d323915cd20327c35151beed5200f7c5daae5022831aef1bd71c39a384ea9740b3e9d88748bf
def sps0D_10_4 := u0DChunkGo 58 2 0x142e4bcdbfccdab42a2531876a6b7052a36343f1c25699538500476fb94935403ff8af7d643bc17a531c5f228566100fd842bcfaad65cc3daef1f034708b3e937b4a880529b3a28c24eedf
def sps0D_10_5 := u0DChunkGo 82 5 0x246852d0d3318106e9540c12aeb5c387f1cfb2d5e10ac34fc7cbf4c6746e204f36d7de9f04256e1f3215651d7caf4930f0192097709dc1c9c44e7dcaa2a72e956915566c927e3d3dc7135560ab802e58f702c32c85d587
def sps0D_10_6 := u0DChunkGo 142 5 0x755ba9ca12780847f500678ec594f596cd1a3ff645fc9b5548a8b21c91179c93a1ceea826d6cc83
def sps0DM_10 := sps0D_10_0 ++ sps0D_10_1 ++ sps0D_10_2 ++ sps0D_10_3 ++ sps0D_10_4 ++ sps0D_10_5 ++ sps0D_10_6
private def bsP_1_0_d : PLift (OkBS bsP_1_0) := ⟨by decide +kernel⟩
private def bsP_1_1_d : PLift (OkBS bsP_1_1) := ⟨by decide +kernel⟩
private def bsP_1_2_d : PLift (OkBS bsP_1_2) := ⟨by decide +kernel⟩
private def bsE_1_0_d : PLift (OkBS bsE_1_0) := ⟨by decide +kernel⟩
private def bsE_1_1_d : PLift (OkBS bsE_1_1) := ⟨by decide +kernel⟩
private def bsP_3_0_d : PLift (OkBS bsP_3_0) := ⟨by decide +kernel⟩
private def bsP_3_1_d : PLift (OkBS bsP_3_1) := ⟨by decide +kernel⟩
private def bsP_3_2_d : PLift (OkBS bsP_3_2) := ⟨by decide +kernel⟩
private def bsP_3_3_d : PLift (OkBS bsP_3_3) := ⟨by decide +kernel⟩
private def bsE_3_0_d : PLift (OkBS bsE_3_0) := ⟨by decide +kernel⟩
private def bsE_3_1_d : PLift (OkBS bsE_3_1) := ⟨by decide +kernel⟩
private def bsE_3_2_d : PLift (OkBS bsE_3_2) := ⟨by decide +kernel⟩
private def bsE_3_3_d : PLift (OkBS bsE_3_3) := ⟨by decide +kernel⟩
private def bsP_4_0_d : PLift (OkBS bsP_4_0) := ⟨by decide +kernel⟩
private def bsP_4_1_d : PLift (OkBS bsP_4_1) := ⟨by decide +kernel⟩
private def bsP_4_2_d : PLift (OkBS bsP_4_2) := ⟨by decide +kernel⟩
private def bsE_4_0_d : PLift (OkBS bsE_4_0) := ⟨by decide +kernel⟩
private def bsE_4_1_d : PLift (OkBS bsE_4_1) := ⟨by decide +kernel⟩
private def bsP_6_0_d : PLift (OkBS bsP_6_0) := ⟨by decide +kernel⟩
private def bsP_6_1_d : PLift (OkBS bsP_6_1) := ⟨by decide +kernel⟩
private def bsP_6_2_d : PLift (OkBS bsP_6_2) := ⟨by decide +kernel⟩
private def bsE_6_0_d : PLift (OkBS bsE_6_0) := ⟨by decide +kernel⟩
private def bsE_6_1_d : PLift (OkBS bsE_6_1) := ⟨by decide +kernel⟩
private def bsP_8_0_d : PLift (OkBS bsP_8_0) := ⟨by decide +kernel⟩
private def bsP_8_1_d : PLift (OkBS bsP_8_1) := ⟨by decide +kernel⟩
private def bsP_8_2_d : PLift (OkBS bsP_8_2) := ⟨by decide +kernel⟩
private def bsP_8_3_d : PLift (OkBS bsP_8_3) := ⟨by decide +kernel⟩
private def bsP_8_4_d : PLift (OkBS bsP_8_4) := ⟨by decide +kernel⟩
private def bsE_8_0_d : PLift (OkBS bsE_8_0) := ⟨by decide +kernel⟩
private def bsE_8_1_d : PLift (OkBS bsE_8_1) := ⟨by decide +kernel⟩
private def bsP_10_0_d : PLift (OkBS bsP_10_0) := ⟨by decide +kernel⟩
private def bsP_10_1_d : PLift (OkBS bsP_10_1) := ⟨by decide +kernel⟩
private def bsP_10_2_d : PLift (OkBS bsP_10_2) := ⟨by decide +kernel⟩
private def bsE_10_0_d : PLift (OkBS bsE_10_0) := ⟨by decide +kernel⟩
private def bsE_10_1_d : PLift (OkBS bsE_10_1) := ⟨by decide +kernel⟩
private def lowChains_d : PLift (lowChainsB = true) := ⟨by decide +kernel⟩
private def upChains_c1_d : PLift (upChainsC1B = true) := ⟨by decide +kernel⟩
private def upChains_c2_d : PLift (upChainsC2B = true) := ⟨by decide +kernel⟩
private def bsH0_d : PLift (bsH0.all checkBandSpecFull = true) := ⟨by decide +kernel⟩
private def regAH0Inf_d : PLift (checkRegAH0Inf bsH0Tree = true) := ⟨by decide +kernel⟩
private def finTU_1_0_d : PLift (OkTU finTU_1_0) := ⟨by decide +kernel⟩
private def finTU_1_1_d : PLift (OkTU finTU_1_1) := ⟨by decide +kernel⟩
private def finTU_1_2_d : PLift (OkTU finTU_1_2) := ⟨by decide +kernel⟩
private def finTU_1_3_d : PLift (OkTU finTU_1_3) := ⟨by decide +kernel⟩
private def finTU_1_4_d : PLift (OkTU finTU_1_4) := ⟨by decide +kernel⟩
private def finTU_1_5_d : PLift (OkTU finTU_1_5) := ⟨by decide +kernel⟩
private def finTU_1_6_d : PLift (OkTU finTU_1_6) := ⟨by decide +kernel⟩
private def finTU_1_7_d : PLift (OkTU finTU_1_7) := ⟨by decide +kernel⟩
private def finTU_1_8_d : PLift (OkTU finTU_1_8) := ⟨by decide +kernel⟩
private def finTU_1_9_d : PLift (OkTU finTU_1_9) := ⟨by decide +kernel⟩
private def finTU_1_10_d : PLift (OkTU finTU_1_10) := ⟨by decide +kernel⟩
private def finTU_1_11_d : PLift (OkTU finTU_1_11) := ⟨by decide +kernel⟩
private def finTU_1_12_d : PLift (OkTU finTU_1_12) := ⟨by decide +kernel⟩
private def finTU_1_13_d : PLift (OkTU finTU_1_13) := ⟨by decide +kernel⟩
private def finTU_1_14_d : PLift (OkTU finTU_1_14) := ⟨by decide +kernel⟩
private def finTU_1_15_d : PLift (OkTU finTU_1_15) := ⟨by decide +kernel⟩
private def finTU_1_16_d : PLift (OkTU finTU_1_16) := ⟨by decide +kernel⟩
private def finTU_1_17_d : PLift (OkTU finTU_1_17) := ⟨by decide +kernel⟩
private def finTU_1_18_d : PLift (OkTU finTU_1_18) := ⟨by decide +kernel⟩
private def finTU_1_19_d : PLift (OkTU finTU_1_19) := ⟨by decide +kernel⟩
private def finTU_1_20_d : PLift (OkTU finTU_1_20) := ⟨by decide +kernel⟩
private def finTU_1_21_d : PLift (OkTU finTU_1_21) := ⟨by decide +kernel⟩
private def finTU_1_22_d : PLift (OkTU finTU_1_22) := ⟨by decide +kernel⟩
private def finTU_1_23_d : PLift (OkTU finTU_1_23) := ⟨by decide +kernel⟩
private def finTU_1_24_d : PLift (OkTU finTU_1_24) := ⟨by decide +kernel⟩
private def finTU_1_25_d : PLift (OkTU finTU_1_25) := ⟨by decide +kernel⟩
private def finTU_1_26_d : PLift (OkTU finTU_1_26) := ⟨by decide +kernel⟩
private def finTU_1_27_d : PLift (OkTU finTU_1_27) := ⟨by decide +kernel⟩
private def finTU_1_28_d : PLift (OkTU finTU_1_28) := ⟨by decide +kernel⟩
private def finTU_1_29_d : PLift (OkTU finTU_1_29) := ⟨by decide +kernel⟩
private def sps0D_1_0_d : PLift (Ok0D sps0D_1_0) := ⟨by decide +kernel⟩
private def sps0D_1_1_d : PLift (Ok0D sps0D_1_1) := ⟨by decide +kernel⟩
private def sps0D_1_2_d : PLift (Ok0D sps0D_1_2) := ⟨by decide +kernel⟩
private def sps0D_1_3_d : PLift (Ok0D sps0D_1_3) := ⟨by decide +kernel⟩
private def sps0D_1_4_d : PLift (Ok0D sps0D_1_4) := ⟨by decide +kernel⟩
private def sps0D_1_5_d : PLift (Ok0D sps0D_1_5) := ⟨by decide +kernel⟩
private def sps0D_1_6_d : PLift (Ok0D sps0D_1_6) := ⟨by decide +kernel⟩
private def sps0D_1_7_d : PLift (Ok0D sps0D_1_7) := ⟨by decide +kernel⟩
private def sps0D_1_8_d : PLift (Ok0D sps0D_1_8) := ⟨by decide +kernel⟩
private def finRem_1_0_d : PLift (checkRemRowsFast 1 0 40 bsRem_1 sps0DM_1 finTUM_1 = true) := ⟨by decide +kernel⟩
private def finRem_1_1_d : PLift (checkRemRowsFast 1 40 38 bsRem_1 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_3_0_d : PLift (OkTU finTU_3_0) := ⟨by decide +kernel⟩
private def finTU_3_1_d : PLift (OkTU finTU_3_1) := ⟨by decide +kernel⟩
private def finTU_3_2_d : PLift (OkTU finTU_3_2) := ⟨by decide +kernel⟩
private def finTU_3_3_d : PLift (OkTU finTU_3_3) := ⟨by decide +kernel⟩
private def finTU_3_4_d : PLift (OkTU finTU_3_4) := ⟨by decide +kernel⟩
private def finTU_3_5_d : PLift (OkTU finTU_3_5) := ⟨by decide +kernel⟩
private def finTU_3_6_d : PLift (OkTU finTU_3_6) := ⟨by decide +kernel⟩
private def finTU_3_7_d : PLift (OkTU finTU_3_7) := ⟨by decide +kernel⟩
private def finTU_3_8_d : PLift (OkTU finTU_3_8) := ⟨by decide +kernel⟩
private def finTU_3_9_d : PLift (OkTU finTU_3_9) := ⟨by decide +kernel⟩
private def finTU_3_10_d : PLift (OkTU finTU_3_10) := ⟨by decide +kernel⟩
private def finTU_3_11_d : PLift (OkTU finTU_3_11) := ⟨by decide +kernel⟩
private def finTU_3_12_d : PLift (OkTU finTU_3_12) := ⟨by decide +kernel⟩
private def finTU_3_13_d : PLift (OkTU finTU_3_13) := ⟨by decide +kernel⟩
private def finTU_3_14_d : PLift (OkTU finTU_3_14) := ⟨by decide +kernel⟩
private def finTU_3_15_d : PLift (OkTU finTU_3_15) := ⟨by decide +kernel⟩
private def finTU_3_16_d : PLift (OkTU finTU_3_16) := ⟨by decide +kernel⟩
private def finTU_3_17_d : PLift (OkTU finTU_3_17) := ⟨by decide +kernel⟩
private def finTU_3_18_d : PLift (OkTU finTU_3_18) := ⟨by decide +kernel⟩
private def finTU_3_19_d : PLift (OkTU finTU_3_19) := ⟨by decide +kernel⟩
private def finTU_3_20_d : PLift (OkTU finTU_3_20) := ⟨by decide +kernel⟩
private def finTU_3_21_d : PLift (OkTU finTU_3_21) := ⟨by decide +kernel⟩
private def finTU_3_22_d : PLift (OkTU finTU_3_22) := ⟨by decide +kernel⟩
private def finTU_3_23_d : PLift (OkTU finTU_3_23) := ⟨by decide +kernel⟩
private def finTU_3_24_d : PLift (OkTU finTU_3_24) := ⟨by decide +kernel⟩
private def finTU_3_25_d : PLift (OkTU finTU_3_25) := ⟨by decide +kernel⟩
private def finTU_3_26_d : PLift (OkTU finTU_3_26) := ⟨by decide +kernel⟩
private def finTU_3_27_d : PLift (OkTU finTU_3_27) := ⟨by decide +kernel⟩
private def sps0D_3_0_d : PLift (Ok0D sps0D_3_0) := ⟨by decide +kernel⟩
private def sps0D_3_1_d : PLift (Ok0D sps0D_3_1) := ⟨by decide +kernel⟩
private def sps0D_3_2_d : PLift (Ok0D sps0D_3_2) := ⟨by decide +kernel⟩
private def sps0D_3_3_d : PLift (Ok0D sps0D_3_3) := ⟨by decide +kernel⟩
private def sps0D_3_4_d : PLift (Ok0D sps0D_3_4) := ⟨by decide +kernel⟩
private def sps0D_3_5_d : PLift (Ok0D sps0D_3_5) := ⟨by decide +kernel⟩
private def sps0D_3_6_d : PLift (Ok0D sps0D_3_6) := ⟨by decide +kernel⟩
private def sps0D_3_7_d : PLift (Ok0D sps0D_3_7) := ⟨by decide +kernel⟩
private def sps0D_3_8_d : PLift (Ok0D sps0D_3_8) := ⟨by decide +kernel⟩
private def sps0D_3_9_d : PLift (Ok0D sps0D_3_9) := ⟨by decide +kernel⟩
private def sps0D_3_10_d : PLift (Ok0D sps0D_3_10) := ⟨by decide +kernel⟩
private def sps0D_3_11_d : PLift (Ok0D sps0D_3_11) := ⟨by decide +kernel⟩
private def sps0D_3_12_d : PLift (Ok0D sps0D_3_12) := ⟨by decide +kernel⟩
private def sps0D_3_13_d : PLift (Ok0D sps0D_3_13) := ⟨by decide +kernel⟩
private def sps0D_3_14_d : PLift (Ok0D sps0D_3_14) := ⟨by decide +kernel⟩
private def sps0D_3_15_d : PLift (Ok0D sps0D_3_15) := ⟨by decide +kernel⟩
private def sps0D_3_16_d : PLift (Ok0D sps0D_3_16) := ⟨by decide +kernel⟩
private def sps0D_3_17_d : PLift (Ok0D sps0D_3_17) := ⟨by decide +kernel⟩
private def finRem_3_0_d : PLift (checkRemRowsFast 3 0 40 bsRem_3 sps0DM_3 finTUM_3 = true) := ⟨by decide +kernel⟩
private def finRem_3_1_d : PLift (checkRemRowsFast 3 40 38 bsRem_3 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_4_0_d : PLift (OkTU finTU_4_0) := ⟨by decide +kernel⟩
private def finTU_4_1_d : PLift (OkTU finTU_4_1) := ⟨by decide +kernel⟩
private def finTU_4_2_d : PLift (OkTU finTU_4_2) := ⟨by decide +kernel⟩
private def finTU_4_3_d : PLift (OkTU finTU_4_3) := ⟨by decide +kernel⟩
private def finTU_4_4_d : PLift (OkTU finTU_4_4) := ⟨by decide +kernel⟩
private def finTU_4_5_d : PLift (OkTU finTU_4_5) := ⟨by decide +kernel⟩
private def finTU_4_6_d : PLift (OkTU finTU_4_6) := ⟨by decide +kernel⟩
private def finTU_4_7_d : PLift (OkTU finTU_4_7) := ⟨by decide +kernel⟩
private def finTU_4_8_d : PLift (OkTU finTU_4_8) := ⟨by decide +kernel⟩
private def finTU_4_9_d : PLift (OkTU finTU_4_9) := ⟨by decide +kernel⟩
private def finTU_4_10_d : PLift (OkTU finTU_4_10) := ⟨by decide +kernel⟩
private def finTU_4_11_d : PLift (OkTU finTU_4_11) := ⟨by decide +kernel⟩
private def finTU_4_12_d : PLift (OkTU finTU_4_12) := ⟨by decide +kernel⟩
private def finTU_4_13_d : PLift (OkTU finTU_4_13) := ⟨by decide +kernel⟩
private def finTU_4_14_d : PLift (OkTU finTU_4_14) := ⟨by decide +kernel⟩
private def finTU_4_15_d : PLift (OkTU finTU_4_15) := ⟨by decide +kernel⟩
private def finTU_4_16_d : PLift (OkTU finTU_4_16) := ⟨by decide +kernel⟩
private def finTU_4_17_d : PLift (OkTU finTU_4_17) := ⟨by decide +kernel⟩
private def finTU_4_18_d : PLift (OkTU finTU_4_18) := ⟨by decide +kernel⟩
private def finTU_4_19_d : PLift (OkTU finTU_4_19) := ⟨by decide +kernel⟩
private def finTU_4_20_d : PLift (OkTU finTU_4_20) := ⟨by decide +kernel⟩
private def finTU_4_21_d : PLift (OkTU finTU_4_21) := ⟨by decide +kernel⟩
private def finTU_4_22_d : PLift (OkTU finTU_4_22) := ⟨by decide +kernel⟩
private def finTU_4_23_d : PLift (OkTU finTU_4_23) := ⟨by decide +kernel⟩
private def finTU_4_24_d : PLift (OkTU finTU_4_24) := ⟨by decide +kernel⟩
private def finTU_4_25_d : PLift (OkTU finTU_4_25) := ⟨by decide +kernel⟩
private def sps0D_4_0_d : PLift (Ok0D sps0D_4_0) := ⟨by decide +kernel⟩
private def sps0D_4_1_d : PLift (Ok0D sps0D_4_1) := ⟨by decide +kernel⟩
private def sps0D_4_2_d : PLift (Ok0D sps0D_4_2) := ⟨by decide +kernel⟩
private def sps0D_4_3_d : PLift (Ok0D sps0D_4_3) := ⟨by decide +kernel⟩
private def sps0D_4_4_d : PLift (Ok0D sps0D_4_4) := ⟨by decide +kernel⟩
private def sps0D_4_5_d : PLift (Ok0D sps0D_4_5) := ⟨by decide +kernel⟩
private def sps0D_4_6_d : PLift (Ok0D sps0D_4_6) := ⟨by decide +kernel⟩
private def sps0D_4_7_d : PLift (Ok0D sps0D_4_7) := ⟨by decide +kernel⟩
private def sps0D_4_8_d : PLift (Ok0D sps0D_4_8) := ⟨by decide +kernel⟩
private def finRem_4_0_d : PLift (checkRemRowsFast 4 0 40 bsRem_4 sps0DM_4 finTUM_4 = true) := ⟨by decide +kernel⟩
private def finRem_4_1_d : PLift (checkRemRowsFast 4 40 38 bsRem_4 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_6_0_d : PLift (OkTU finTU_6_0) := ⟨by decide +kernel⟩
private def finTU_6_1_d : PLift (OkTU finTU_6_1) := ⟨by decide +kernel⟩
private def finTU_6_2_d : PLift (OkTU finTU_6_2) := ⟨by decide +kernel⟩
private def finTU_6_3_d : PLift (OkTU finTU_6_3) := ⟨by decide +kernel⟩
private def finTU_6_4_d : PLift (OkTU finTU_6_4) := ⟨by decide +kernel⟩
private def finTU_6_5_d : PLift (OkTU finTU_6_5) := ⟨by decide +kernel⟩
private def finTU_6_6_d : PLift (OkTU finTU_6_6) := ⟨by decide +kernel⟩
private def finTU_6_7_d : PLift (OkTU finTU_6_7) := ⟨by decide +kernel⟩
private def finTU_6_8_d : PLift (OkTU finTU_6_8) := ⟨by decide +kernel⟩
private def finTU_6_9_d : PLift (OkTU finTU_6_9) := ⟨by decide +kernel⟩
private def finTU_6_10_d : PLift (OkTU finTU_6_10) := ⟨by decide +kernel⟩
private def finTU_6_11_d : PLift (OkTU finTU_6_11) := ⟨by decide +kernel⟩
private def finTU_6_12_d : PLift (OkTU finTU_6_12) := ⟨by decide +kernel⟩
private def finTU_6_13_d : PLift (OkTU finTU_6_13) := ⟨by decide +kernel⟩
private def finTU_6_14_d : PLift (OkTU finTU_6_14) := ⟨by decide +kernel⟩
private def finTU_6_15_d : PLift (OkTU finTU_6_15) := ⟨by decide +kernel⟩
private def finTU_6_16_d : PLift (OkTU finTU_6_16) := ⟨by decide +kernel⟩
private def finTU_6_17_d : PLift (OkTU finTU_6_17) := ⟨by decide +kernel⟩
private def finTU_6_18_d : PLift (OkTU finTU_6_18) := ⟨by decide +kernel⟩
private def finTU_6_19_d : PLift (OkTU finTU_6_19) := ⟨by decide +kernel⟩
private def finTU_6_20_d : PLift (OkTU finTU_6_20) := ⟨by decide +kernel⟩
private def finTU_6_21_d : PLift (OkTU finTU_6_21) := ⟨by decide +kernel⟩
private def finTU_6_22_d : PLift (OkTU finTU_6_22) := ⟨by decide +kernel⟩
private def finTU_6_23_d : PLift (OkTU finTU_6_23) := ⟨by decide +kernel⟩
private def sps0D_6_0_d : PLift (Ok0D sps0D_6_0) := ⟨by decide +kernel⟩
private def sps0D_6_1_d : PLift (Ok0D sps0D_6_1) := ⟨by decide +kernel⟩
private def sps0D_6_2_d : PLift (Ok0D sps0D_6_2) := ⟨by decide +kernel⟩
private def sps0D_6_3_d : PLift (Ok0D sps0D_6_3) := ⟨by decide +kernel⟩
private def sps0D_6_4_d : PLift (Ok0D sps0D_6_4) := ⟨by decide +kernel⟩
private def sps0D_6_5_d : PLift (Ok0D sps0D_6_5) := ⟨by decide +kernel⟩
private def finRem_6_0_d : PLift (checkRemRowsFast 6 0 40 bsRem_6 sps0DM_6 finTUM_6 = true) := ⟨by decide +kernel⟩
private def finRem_6_1_d : PLift (checkRemRowsFast 6 40 38 bsRem_6 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_8_0_d : PLift (OkTU finTU_8_0) := ⟨by decide +kernel⟩
private def finTU_8_1_d : PLift (OkTU finTU_8_1) := ⟨by decide +kernel⟩
private def finTU_8_2_d : PLift (OkTU finTU_8_2) := ⟨by decide +kernel⟩
private def finTU_8_3_d : PLift (OkTU finTU_8_3) := ⟨by decide +kernel⟩
private def finTU_8_4_d : PLift (OkTU finTU_8_4) := ⟨by decide +kernel⟩
private def finTU_8_5_d : PLift (OkTU finTU_8_5) := ⟨by decide +kernel⟩
private def finTU_8_6_d : PLift (OkTU finTU_8_6) := ⟨by decide +kernel⟩
private def finTU_8_7_d : PLift (OkTU finTU_8_7) := ⟨by decide +kernel⟩
private def finTU_8_8_d : PLift (OkTU finTU_8_8) := ⟨by decide +kernel⟩
private def finTU_8_9_d : PLift (OkTU finTU_8_9) := ⟨by decide +kernel⟩
private def finTU_8_10_d : PLift (OkTU finTU_8_10) := ⟨by decide +kernel⟩
private def finTU_8_11_d : PLift (OkTU finTU_8_11) := ⟨by decide +kernel⟩
private def finTU_8_12_d : PLift (OkTU finTU_8_12) := ⟨by decide +kernel⟩
private def finTU_8_13_d : PLift (OkTU finTU_8_13) := ⟨by decide +kernel⟩
private def finTU_8_14_d : PLift (OkTU finTU_8_14) := ⟨by decide +kernel⟩
private def finTU_8_15_d : PLift (OkTU finTU_8_15) := ⟨by decide +kernel⟩
private def finTU_8_16_d : PLift (OkTU finTU_8_16) := ⟨by decide +kernel⟩
private def finTU_8_17_d : PLift (OkTU finTU_8_17) := ⟨by decide +kernel⟩
private def sps0D_8_0_d : PLift (Ok0D sps0D_8_0) := ⟨by decide +kernel⟩
private def sps0D_8_1_d : PLift (Ok0D sps0D_8_1) := ⟨by decide +kernel⟩
private def sps0D_8_2_d : PLift (Ok0D sps0D_8_2) := ⟨by decide +kernel⟩
private def sps0D_8_3_d : PLift (Ok0D sps0D_8_3) := ⟨by decide +kernel⟩
private def sps0D_8_4_d : PLift (Ok0D sps0D_8_4) := ⟨by decide +kernel⟩
private def sps0D_8_5_d : PLift (Ok0D sps0D_8_5) := ⟨by decide +kernel⟩
private def sps0D_8_6_d : PLift (Ok0D sps0D_8_6) := ⟨by decide +kernel⟩
private def sps0D_8_7_d : PLift (Ok0D sps0D_8_7) := ⟨by decide +kernel⟩
private def sps0D_8_8_d : PLift (Ok0D sps0D_8_8) := ⟨by decide +kernel⟩
private def sps0D_8_9_d : PLift (Ok0D sps0D_8_9) := ⟨by decide +kernel⟩
private def sps0D_8_10_d : PLift (Ok0D sps0D_8_10) := ⟨by decide +kernel⟩
private def sps0D_8_11_d : PLift (Ok0D sps0D_8_11) := ⟨by decide +kernel⟩
private def sps0D_8_12_d : PLift (Ok0D sps0D_8_12) := ⟨by decide +kernel⟩
private def sps0D_8_13_d : PLift (Ok0D sps0D_8_13) := ⟨by decide +kernel⟩
private def sps0D_8_14_d : PLift (Ok0D sps0D_8_14) := ⟨by decide +kernel⟩
private def finRem_8_0_d : PLift (checkRemRowsFast 8 0 40 bsRem_8 sps0DM_8 finTUM_8 = true) := ⟨by decide +kernel⟩
private def finRem_8_1_d : PLift (checkRemRowsFast 8 40 38 bsRem_8 [] [] = true) := ⟨by decide +kernel⟩
private def finTU_10_0_d : PLift (OkTU finTU_10_0) := ⟨by decide +kernel⟩
private def finTU_10_1_d : PLift (OkTU finTU_10_1) := ⟨by decide +kernel⟩
private def finTU_10_2_d : PLift (OkTU finTU_10_2) := ⟨by decide +kernel⟩
private def finTU_10_3_d : PLift (OkTU finTU_10_3) := ⟨by decide +kernel⟩
private def finTU_10_4_d : PLift (OkTU finTU_10_4) := ⟨by decide +kernel⟩
private def finTU_10_5_d : PLift (OkTU finTU_10_5) := ⟨by decide +kernel⟩
private def finTU_10_6_d : PLift (OkTU finTU_10_6) := ⟨by decide +kernel⟩
private def finTU_10_7_d : PLift (OkTU finTU_10_7) := ⟨by decide +kernel⟩
private def finTU_10_8_d : PLift (OkTU finTU_10_8) := ⟨by decide +kernel⟩
private def finTU_10_9_d : PLift (OkTU finTU_10_9) := ⟨by decide +kernel⟩
private def finTU_10_10_d : PLift (OkTU finTU_10_10) := ⟨by decide +kernel⟩
private def finTU_10_11_d : PLift (OkTU finTU_10_11) := ⟨by decide +kernel⟩
private def finTU_10_12_d : PLift (OkTU finTU_10_12) := ⟨by decide +kernel⟩
private def finTU_10_13_d : PLift (OkTU finTU_10_13) := ⟨by decide +kernel⟩
private def finTU_10_14_d : PLift (OkTU finTU_10_14) := ⟨by decide +kernel⟩
private def sps0D_10_0_d : PLift (Ok0D sps0D_10_0) := ⟨by decide +kernel⟩
private def sps0D_10_1_d : PLift (Ok0D sps0D_10_1) := ⟨by decide +kernel⟩
private def sps0D_10_2_d : PLift (Ok0D sps0D_10_2) := ⟨by decide +kernel⟩
private def sps0D_10_3_d : PLift (Ok0D sps0D_10_3) := ⟨by decide +kernel⟩
private def sps0D_10_4_d : PLift (Ok0D sps0D_10_4) := ⟨by decide +kernel⟩
private def sps0D_10_5_d : PLift (Ok0D sps0D_10_5) := ⟨by decide +kernel⟩
private def sps0D_10_6_d : PLift (Ok0D sps0D_10_6) := ⟨by decide +kernel⟩
private def finRem_10_0_d : PLift (checkRemRowsFast 10 0 40 bsRem_10 sps0DM_10 finTUM_10 = true) := ⟨by decide +kernel⟩
private def finRem_10_1_d : PLift (checkRemRowsFast 10 40 38 bsRem_10 [] [] = true) := ⟨by decide +kernel⟩
lemma bsP_1_0_ok : OkBS bsP_1_0 := bsP_1_0_d.down
lemma bsP_1_1_ok : OkBS bsP_1_1 := bsP_1_1_d.down
lemma bsP_1_2_ok : OkBS bsP_1_2 := bsP_1_2_d.down
lemma bsP_1_ok : OkBS bsP_1 := all_app (all_app (bsP_1_0_ok) (bsP_1_1_ok)) (bsP_1_2_ok)
lemma bsE_1_0_ok : OkBS bsE_1_0 := bsE_1_0_d.down
lemma bsE_1_1_ok : OkBS bsE_1_1 := bsE_1_1_d.down
lemma bsE_1_ok : OkBS bsE_1 := all_app (bsE_1_0_ok) (bsE_1_1_ok)
lemma bsP_3_0_ok : OkBS bsP_3_0 := bsP_3_0_d.down
lemma bsP_3_1_ok : OkBS bsP_3_1 := bsP_3_1_d.down
lemma bsP_3_2_ok : OkBS bsP_3_2 := bsP_3_2_d.down
lemma bsP_3_3_ok : OkBS bsP_3_3 := bsP_3_3_d.down
lemma bsP_3_ok : OkBS bsP_3 := all_app (all_app (all_app (bsP_3_0_ok) (bsP_3_1_ok)) (bsP_3_2_ok)) (bsP_3_3_ok)
lemma bsE_3_0_ok : OkBS bsE_3_0 := bsE_3_0_d.down
lemma bsE_3_1_ok : OkBS bsE_3_1 := bsE_3_1_d.down
lemma bsE_3_2_ok : OkBS bsE_3_2 := bsE_3_2_d.down
lemma bsE_3_3_ok : OkBS bsE_3_3 := bsE_3_3_d.down
lemma bsE_3_ok : OkBS bsE_3 := all_app (all_app (all_app (bsE_3_0_ok) (bsE_3_1_ok)) (bsE_3_2_ok)) (bsE_3_3_ok)
lemma bsP_4_0_ok : OkBS bsP_4_0 := bsP_4_0_d.down
lemma bsP_4_1_ok : OkBS bsP_4_1 := bsP_4_1_d.down
lemma bsP_4_2_ok : OkBS bsP_4_2 := bsP_4_2_d.down
lemma bsP_4_ok : OkBS bsP_4 := all_app (all_app (bsP_4_0_ok) (bsP_4_1_ok)) (bsP_4_2_ok)
lemma bsE_4_0_ok : OkBS bsE_4_0 := bsE_4_0_d.down
lemma bsE_4_1_ok : OkBS bsE_4_1 := bsE_4_1_d.down
lemma bsE_4_ok : OkBS bsE_4 := all_app (bsE_4_0_ok) (bsE_4_1_ok)
lemma bsP_6_0_ok : OkBS bsP_6_0 := bsP_6_0_d.down
lemma bsP_6_1_ok : OkBS bsP_6_1 := bsP_6_1_d.down
lemma bsP_6_2_ok : OkBS bsP_6_2 := bsP_6_2_d.down
lemma bsP_6_ok : OkBS bsP_6 := all_app (all_app (bsP_6_0_ok) (bsP_6_1_ok)) (bsP_6_2_ok)
lemma bsE_6_0_ok : OkBS bsE_6_0 := bsE_6_0_d.down
lemma bsE_6_1_ok : OkBS bsE_6_1 := bsE_6_1_d.down
lemma bsE_6_ok : OkBS bsE_6 := all_app (bsE_6_0_ok) (bsE_6_1_ok)
lemma bsP_8_0_ok : OkBS bsP_8_0 := bsP_8_0_d.down
lemma bsP_8_1_ok : OkBS bsP_8_1 := bsP_8_1_d.down
lemma bsP_8_2_ok : OkBS bsP_8_2 := bsP_8_2_d.down
lemma bsP_8_3_ok : OkBS bsP_8_3 := bsP_8_3_d.down
lemma bsP_8_4_ok : OkBS bsP_8_4 := bsP_8_4_d.down
lemma bsP_8_ok : OkBS bsP_8 := all_app (all_app (all_app (all_app (bsP_8_0_ok) (bsP_8_1_ok)) (bsP_8_2_ok)) (bsP_8_3_ok)) (bsP_8_4_ok)
lemma bsE_8_0_ok : OkBS bsE_8_0 := bsE_8_0_d.down
lemma bsE_8_1_ok : OkBS bsE_8_1 := bsE_8_1_d.down
lemma bsE_8_ok : OkBS bsE_8 := all_app (bsE_8_0_ok) (bsE_8_1_ok)
lemma bsP_10_0_ok : OkBS bsP_10_0 := bsP_10_0_d.down
lemma bsP_10_1_ok : OkBS bsP_10_1 := bsP_10_1_d.down
lemma bsP_10_2_ok : OkBS bsP_10_2 := bsP_10_2_d.down
lemma bsP_10_ok : OkBS bsP_10 := all_app (all_app (bsP_10_0_ok) (bsP_10_1_ok)) (bsP_10_2_ok)
lemma bsE_10_0_ok : OkBS bsE_10_0 := bsE_10_0_d.down
lemma bsE_10_1_ok : OkBS bsE_10_1 := bsE_10_1_d.down
lemma bsE_10_ok : OkBS bsE_10 := all_app (bsE_10_0_ok) (bsE_10_1_ok)
lemma lowChains_ok : lowChainsB = true := lowChains_d.down
lemma upChains_c1_ok : upChainsC1B = true := upChains_c1_d.down
lemma upChains_c2_ok : upChainsC2B = true := upChains_c2_d.down
lemma bsH0_ok : bsH0.all checkBandSpecFull = true := bsH0_d.down
lemma regAH0Inf_ok : checkRegAH0Inf bsH0Tree = true := regAH0Inf_d.down
lemma finTU_1_0_ok : OkTU finTU_1_0 := finTU_1_0_d.down
lemma finTU_1_1_ok : OkTU finTU_1_1 := finTU_1_1_d.down
lemma finTU_1_2_ok : OkTU finTU_1_2 := finTU_1_2_d.down
lemma finTU_1_3_ok : OkTU finTU_1_3 := finTU_1_3_d.down
lemma finTU_1_4_ok : OkTU finTU_1_4 := finTU_1_4_d.down
lemma finTU_1_5_ok : OkTU finTU_1_5 := finTU_1_5_d.down
lemma finTU_1_6_ok : OkTU finTU_1_6 := finTU_1_6_d.down
lemma finTU_1_7_ok : OkTU finTU_1_7 := finTU_1_7_d.down
lemma finTU_1_8_ok : OkTU finTU_1_8 := finTU_1_8_d.down
lemma finTU_1_9_ok : OkTU finTU_1_9 := finTU_1_9_d.down
lemma finTU_1_10_ok : OkTU finTU_1_10 := finTU_1_10_d.down
lemma finTU_1_11_ok : OkTU finTU_1_11 := finTU_1_11_d.down
lemma finTU_1_12_ok : OkTU finTU_1_12 := finTU_1_12_d.down
lemma finTU_1_13_ok : OkTU finTU_1_13 := finTU_1_13_d.down
lemma finTU_1_14_ok : OkTU finTU_1_14 := finTU_1_14_d.down
lemma finTU_1_15_ok : OkTU finTU_1_15 := finTU_1_15_d.down
lemma finTU_1_16_ok : OkTU finTU_1_16 := finTU_1_16_d.down
lemma finTU_1_17_ok : OkTU finTU_1_17 := finTU_1_17_d.down
lemma finTU_1_18_ok : OkTU finTU_1_18 := finTU_1_18_d.down
lemma finTU_1_19_ok : OkTU finTU_1_19 := finTU_1_19_d.down
lemma finTU_1_20_ok : OkTU finTU_1_20 := finTU_1_20_d.down
lemma finTU_1_21_ok : OkTU finTU_1_21 := finTU_1_21_d.down
lemma finTU_1_22_ok : OkTU finTU_1_22 := finTU_1_22_d.down
lemma finTU_1_23_ok : OkTU finTU_1_23 := finTU_1_23_d.down
lemma finTU_1_24_ok : OkTU finTU_1_24 := finTU_1_24_d.down
lemma finTU_1_25_ok : OkTU finTU_1_25 := finTU_1_25_d.down
lemma finTU_1_26_ok : OkTU finTU_1_26 := finTU_1_26_d.down
lemma finTU_1_27_ok : OkTU finTU_1_27 := finTU_1_27_d.down
lemma finTU_1_28_ok : OkTU finTU_1_28 := finTU_1_28_d.down
lemma finTU_1_29_ok : OkTU finTU_1_29 := finTU_1_29_d.down
lemma finTUM_1_ok : OkTU finTUM_1 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_1_0_ok) (finTU_1_1_ok)) (finTU_1_2_ok)) (finTU_1_3_ok)) (finTU_1_4_ok)) (finTU_1_5_ok)) (finTU_1_6_ok)) (finTU_1_7_ok)) (finTU_1_8_ok)) (finTU_1_9_ok)) (finTU_1_10_ok)) (finTU_1_11_ok)) (finTU_1_12_ok)) (finTU_1_13_ok)) (finTU_1_14_ok)) (finTU_1_15_ok)) (finTU_1_16_ok)) (finTU_1_17_ok)) (finTU_1_18_ok)) (finTU_1_19_ok)) (finTU_1_20_ok)) (finTU_1_21_ok)) (finTU_1_22_ok)) (finTU_1_23_ok)) (finTU_1_24_ok)) (finTU_1_25_ok)) (finTU_1_26_ok)) (finTU_1_27_ok)) (finTU_1_28_ok)) (finTU_1_29_ok)
lemma sps0D_1_0_ok : Ok0D sps0D_1_0 := sps0D_1_0_d.down
lemma sps0D_1_1_ok : Ok0D sps0D_1_1 := sps0D_1_1_d.down
lemma sps0D_1_2_ok : Ok0D sps0D_1_2 := sps0D_1_2_d.down
lemma sps0D_1_3_ok : Ok0D sps0D_1_3 := sps0D_1_3_d.down
lemma sps0D_1_4_ok : Ok0D sps0D_1_4 := sps0D_1_4_d.down
lemma sps0D_1_5_ok : Ok0D sps0D_1_5 := sps0D_1_5_d.down
lemma sps0D_1_6_ok : Ok0D sps0D_1_6 := sps0D_1_6_d.down
lemma sps0D_1_7_ok : Ok0D sps0D_1_7 := sps0D_1_7_d.down
lemma sps0D_1_8_ok : Ok0D sps0D_1_8 := sps0D_1_8_d.down
lemma sps0DM_1_ok : Ok0D sps0DM_1 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_1_0_ok) (sps0D_1_1_ok)) (sps0D_1_2_ok)) (sps0D_1_3_ok)) (sps0D_1_4_ok)) (sps0D_1_5_ok)) (sps0D_1_6_ok)) (sps0D_1_7_ok)) (sps0D_1_8_ok)
lemma finRem_1_0_ok : checkRemRowsFast 1 0 40 bsRem_1 sps0DM_1 finTUM_1 = true := finRem_1_0_d.down
lemma finRem_1_1_ok : checkRemRowsFast 1 40 38 bsRem_1 [] [] = true := finRem_1_1_d.down
lemma finTU_3_0_ok : OkTU finTU_3_0 := finTU_3_0_d.down
lemma finTU_3_1_ok : OkTU finTU_3_1 := finTU_3_1_d.down
lemma finTU_3_2_ok : OkTU finTU_3_2 := finTU_3_2_d.down
lemma finTU_3_3_ok : OkTU finTU_3_3 := finTU_3_3_d.down
lemma finTU_3_4_ok : OkTU finTU_3_4 := finTU_3_4_d.down
lemma finTU_3_5_ok : OkTU finTU_3_5 := finTU_3_5_d.down
lemma finTU_3_6_ok : OkTU finTU_3_6 := finTU_3_6_d.down
lemma finTU_3_7_ok : OkTU finTU_3_7 := finTU_3_7_d.down
lemma finTU_3_8_ok : OkTU finTU_3_8 := finTU_3_8_d.down
lemma finTU_3_9_ok : OkTU finTU_3_9 := finTU_3_9_d.down
lemma finTU_3_10_ok : OkTU finTU_3_10 := finTU_3_10_d.down
lemma finTU_3_11_ok : OkTU finTU_3_11 := finTU_3_11_d.down
lemma finTU_3_12_ok : OkTU finTU_3_12 := finTU_3_12_d.down
lemma finTU_3_13_ok : OkTU finTU_3_13 := finTU_3_13_d.down
lemma finTU_3_14_ok : OkTU finTU_3_14 := finTU_3_14_d.down
lemma finTU_3_15_ok : OkTU finTU_3_15 := finTU_3_15_d.down
lemma finTU_3_16_ok : OkTU finTU_3_16 := finTU_3_16_d.down
lemma finTU_3_17_ok : OkTU finTU_3_17 := finTU_3_17_d.down
lemma finTU_3_18_ok : OkTU finTU_3_18 := finTU_3_18_d.down
lemma finTU_3_19_ok : OkTU finTU_3_19 := finTU_3_19_d.down
lemma finTU_3_20_ok : OkTU finTU_3_20 := finTU_3_20_d.down
lemma finTU_3_21_ok : OkTU finTU_3_21 := finTU_3_21_d.down
lemma finTU_3_22_ok : OkTU finTU_3_22 := finTU_3_22_d.down
lemma finTU_3_23_ok : OkTU finTU_3_23 := finTU_3_23_d.down
lemma finTU_3_24_ok : OkTU finTU_3_24 := finTU_3_24_d.down
lemma finTU_3_25_ok : OkTU finTU_3_25 := finTU_3_25_d.down
lemma finTU_3_26_ok : OkTU finTU_3_26 := finTU_3_26_d.down
lemma finTU_3_27_ok : OkTU finTU_3_27 := finTU_3_27_d.down
lemma finTUM_3_ok : OkTU finTUM_3 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_3_0_ok) (finTU_3_1_ok)) (finTU_3_2_ok)) (finTU_3_3_ok)) (finTU_3_4_ok)) (finTU_3_5_ok)) (finTU_3_6_ok)) (finTU_3_7_ok)) (finTU_3_8_ok)) (finTU_3_9_ok)) (finTU_3_10_ok)) (finTU_3_11_ok)) (finTU_3_12_ok)) (finTU_3_13_ok)) (finTU_3_14_ok)) (finTU_3_15_ok)) (finTU_3_16_ok)) (finTU_3_17_ok)) (finTU_3_18_ok)) (finTU_3_19_ok)) (finTU_3_20_ok)) (finTU_3_21_ok)) (finTU_3_22_ok)) (finTU_3_23_ok)) (finTU_3_24_ok)) (finTU_3_25_ok)) (finTU_3_26_ok)) (finTU_3_27_ok)
lemma sps0D_3_0_ok : Ok0D sps0D_3_0 := sps0D_3_0_d.down
lemma sps0D_3_1_ok : Ok0D sps0D_3_1 := sps0D_3_1_d.down
lemma sps0D_3_2_ok : Ok0D sps0D_3_2 := sps0D_3_2_d.down
lemma sps0D_3_3_ok : Ok0D sps0D_3_3 := sps0D_3_3_d.down
lemma sps0D_3_4_ok : Ok0D sps0D_3_4 := sps0D_3_4_d.down
lemma sps0D_3_5_ok : Ok0D sps0D_3_5 := sps0D_3_5_d.down
lemma sps0D_3_6_ok : Ok0D sps0D_3_6 := sps0D_3_6_d.down
lemma sps0D_3_7_ok : Ok0D sps0D_3_7 := sps0D_3_7_d.down
lemma sps0D_3_8_ok : Ok0D sps0D_3_8 := sps0D_3_8_d.down
lemma sps0D_3_9_ok : Ok0D sps0D_3_9 := sps0D_3_9_d.down
lemma sps0D_3_10_ok : Ok0D sps0D_3_10 := sps0D_3_10_d.down
lemma sps0D_3_11_ok : Ok0D sps0D_3_11 := sps0D_3_11_d.down
lemma sps0D_3_12_ok : Ok0D sps0D_3_12 := sps0D_3_12_d.down
lemma sps0D_3_13_ok : Ok0D sps0D_3_13 := sps0D_3_13_d.down
lemma sps0D_3_14_ok : Ok0D sps0D_3_14 := sps0D_3_14_d.down
lemma sps0D_3_15_ok : Ok0D sps0D_3_15 := sps0D_3_15_d.down
lemma sps0D_3_16_ok : Ok0D sps0D_3_16 := sps0D_3_16_d.down
lemma sps0D_3_17_ok : Ok0D sps0D_3_17 := sps0D_3_17_d.down
lemma sps0DM_3_ok : Ok0D sps0DM_3 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_3_0_ok) (sps0D_3_1_ok)) (sps0D_3_2_ok)) (sps0D_3_3_ok)) (sps0D_3_4_ok)) (sps0D_3_5_ok)) (sps0D_3_6_ok)) (sps0D_3_7_ok)) (sps0D_3_8_ok)) (sps0D_3_9_ok)) (sps0D_3_10_ok)) (sps0D_3_11_ok)) (sps0D_3_12_ok)) (sps0D_3_13_ok)) (sps0D_3_14_ok)) (sps0D_3_15_ok)) (sps0D_3_16_ok)) (sps0D_3_17_ok)
lemma finRem_3_0_ok : checkRemRowsFast 3 0 40 bsRem_3 sps0DM_3 finTUM_3 = true := finRem_3_0_d.down
lemma finRem_3_1_ok : checkRemRowsFast 3 40 38 bsRem_3 [] [] = true := finRem_3_1_d.down
lemma finTU_4_0_ok : OkTU finTU_4_0 := finTU_4_0_d.down
lemma finTU_4_1_ok : OkTU finTU_4_1 := finTU_4_1_d.down
lemma finTU_4_2_ok : OkTU finTU_4_2 := finTU_4_2_d.down
lemma finTU_4_3_ok : OkTU finTU_4_3 := finTU_4_3_d.down
lemma finTU_4_4_ok : OkTU finTU_4_4 := finTU_4_4_d.down
lemma finTU_4_5_ok : OkTU finTU_4_5 := finTU_4_5_d.down
lemma finTU_4_6_ok : OkTU finTU_4_6 := finTU_4_6_d.down
lemma finTU_4_7_ok : OkTU finTU_4_7 := finTU_4_7_d.down
lemma finTU_4_8_ok : OkTU finTU_4_8 := finTU_4_8_d.down
lemma finTU_4_9_ok : OkTU finTU_4_9 := finTU_4_9_d.down
lemma finTU_4_10_ok : OkTU finTU_4_10 := finTU_4_10_d.down
lemma finTU_4_11_ok : OkTU finTU_4_11 := finTU_4_11_d.down
lemma finTU_4_12_ok : OkTU finTU_4_12 := finTU_4_12_d.down
lemma finTU_4_13_ok : OkTU finTU_4_13 := finTU_4_13_d.down
lemma finTU_4_14_ok : OkTU finTU_4_14 := finTU_4_14_d.down
lemma finTU_4_15_ok : OkTU finTU_4_15 := finTU_4_15_d.down
lemma finTU_4_16_ok : OkTU finTU_4_16 := finTU_4_16_d.down
lemma finTU_4_17_ok : OkTU finTU_4_17 := finTU_4_17_d.down
lemma finTU_4_18_ok : OkTU finTU_4_18 := finTU_4_18_d.down
lemma finTU_4_19_ok : OkTU finTU_4_19 := finTU_4_19_d.down
lemma finTU_4_20_ok : OkTU finTU_4_20 := finTU_4_20_d.down
lemma finTU_4_21_ok : OkTU finTU_4_21 := finTU_4_21_d.down
lemma finTU_4_22_ok : OkTU finTU_4_22 := finTU_4_22_d.down
lemma finTU_4_23_ok : OkTU finTU_4_23 := finTU_4_23_d.down
lemma finTU_4_24_ok : OkTU finTU_4_24 := finTU_4_24_d.down
lemma finTU_4_25_ok : OkTU finTU_4_25 := finTU_4_25_d.down
lemma finTUM_4_ok : OkTU finTUM_4 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_4_0_ok) (finTU_4_1_ok)) (finTU_4_2_ok)) (finTU_4_3_ok)) (finTU_4_4_ok)) (finTU_4_5_ok)) (finTU_4_6_ok)) (finTU_4_7_ok)) (finTU_4_8_ok)) (finTU_4_9_ok)) (finTU_4_10_ok)) (finTU_4_11_ok)) (finTU_4_12_ok)) (finTU_4_13_ok)) (finTU_4_14_ok)) (finTU_4_15_ok)) (finTU_4_16_ok)) (finTU_4_17_ok)) (finTU_4_18_ok)) (finTU_4_19_ok)) (finTU_4_20_ok)) (finTU_4_21_ok)) (finTU_4_22_ok)) (finTU_4_23_ok)) (finTU_4_24_ok)) (finTU_4_25_ok)
lemma sps0D_4_0_ok : Ok0D sps0D_4_0 := sps0D_4_0_d.down
lemma sps0D_4_1_ok : Ok0D sps0D_4_1 := sps0D_4_1_d.down
lemma sps0D_4_2_ok : Ok0D sps0D_4_2 := sps0D_4_2_d.down
lemma sps0D_4_3_ok : Ok0D sps0D_4_3 := sps0D_4_3_d.down
lemma sps0D_4_4_ok : Ok0D sps0D_4_4 := sps0D_4_4_d.down
lemma sps0D_4_5_ok : Ok0D sps0D_4_5 := sps0D_4_5_d.down
lemma sps0D_4_6_ok : Ok0D sps0D_4_6 := sps0D_4_6_d.down
lemma sps0D_4_7_ok : Ok0D sps0D_4_7 := sps0D_4_7_d.down
lemma sps0D_4_8_ok : Ok0D sps0D_4_8 := sps0D_4_8_d.down
lemma sps0DM_4_ok : Ok0D sps0DM_4 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_4_0_ok) (sps0D_4_1_ok)) (sps0D_4_2_ok)) (sps0D_4_3_ok)) (sps0D_4_4_ok)) (sps0D_4_5_ok)) (sps0D_4_6_ok)) (sps0D_4_7_ok)) (sps0D_4_8_ok)
lemma finRem_4_0_ok : checkRemRowsFast 4 0 40 bsRem_4 sps0DM_4 finTUM_4 = true := finRem_4_0_d.down
lemma finRem_4_1_ok : checkRemRowsFast 4 40 38 bsRem_4 [] [] = true := finRem_4_1_d.down
lemma finTU_6_0_ok : OkTU finTU_6_0 := finTU_6_0_d.down
lemma finTU_6_1_ok : OkTU finTU_6_1 := finTU_6_1_d.down
lemma finTU_6_2_ok : OkTU finTU_6_2 := finTU_6_2_d.down
lemma finTU_6_3_ok : OkTU finTU_6_3 := finTU_6_3_d.down
lemma finTU_6_4_ok : OkTU finTU_6_4 := finTU_6_4_d.down
lemma finTU_6_5_ok : OkTU finTU_6_5 := finTU_6_5_d.down
lemma finTU_6_6_ok : OkTU finTU_6_6 := finTU_6_6_d.down
lemma finTU_6_7_ok : OkTU finTU_6_7 := finTU_6_7_d.down
lemma finTU_6_8_ok : OkTU finTU_6_8 := finTU_6_8_d.down
lemma finTU_6_9_ok : OkTU finTU_6_9 := finTU_6_9_d.down
lemma finTU_6_10_ok : OkTU finTU_6_10 := finTU_6_10_d.down
lemma finTU_6_11_ok : OkTU finTU_6_11 := finTU_6_11_d.down
lemma finTU_6_12_ok : OkTU finTU_6_12 := finTU_6_12_d.down
lemma finTU_6_13_ok : OkTU finTU_6_13 := finTU_6_13_d.down
lemma finTU_6_14_ok : OkTU finTU_6_14 := finTU_6_14_d.down
lemma finTU_6_15_ok : OkTU finTU_6_15 := finTU_6_15_d.down
lemma finTU_6_16_ok : OkTU finTU_6_16 := finTU_6_16_d.down
lemma finTU_6_17_ok : OkTU finTU_6_17 := finTU_6_17_d.down
lemma finTU_6_18_ok : OkTU finTU_6_18 := finTU_6_18_d.down
lemma finTU_6_19_ok : OkTU finTU_6_19 := finTU_6_19_d.down
lemma finTU_6_20_ok : OkTU finTU_6_20 := finTU_6_20_d.down
lemma finTU_6_21_ok : OkTU finTU_6_21 := finTU_6_21_d.down
lemma finTU_6_22_ok : OkTU finTU_6_22 := finTU_6_22_d.down
lemma finTU_6_23_ok : OkTU finTU_6_23 := finTU_6_23_d.down
lemma finTUM_6_ok : OkTU finTUM_6 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_6_0_ok) (finTU_6_1_ok)) (finTU_6_2_ok)) (finTU_6_3_ok)) (finTU_6_4_ok)) (finTU_6_5_ok)) (finTU_6_6_ok)) (finTU_6_7_ok)) (finTU_6_8_ok)) (finTU_6_9_ok)) (finTU_6_10_ok)) (finTU_6_11_ok)) (finTU_6_12_ok)) (finTU_6_13_ok)) (finTU_6_14_ok)) (finTU_6_15_ok)) (finTU_6_16_ok)) (finTU_6_17_ok)) (finTU_6_18_ok)) (finTU_6_19_ok)) (finTU_6_20_ok)) (finTU_6_21_ok)) (finTU_6_22_ok)) (finTU_6_23_ok)
lemma sps0D_6_0_ok : Ok0D sps0D_6_0 := sps0D_6_0_d.down
lemma sps0D_6_1_ok : Ok0D sps0D_6_1 := sps0D_6_1_d.down
lemma sps0D_6_2_ok : Ok0D sps0D_6_2 := sps0D_6_2_d.down
lemma sps0D_6_3_ok : Ok0D sps0D_6_3 := sps0D_6_3_d.down
lemma sps0D_6_4_ok : Ok0D sps0D_6_4 := sps0D_6_4_d.down
lemma sps0D_6_5_ok : Ok0D sps0D_6_5 := sps0D_6_5_d.down
lemma sps0DM_6_ok : Ok0D sps0DM_6 := all_app (all_app (all_app (all_app (all_app (sps0D_6_0_ok) (sps0D_6_1_ok)) (sps0D_6_2_ok)) (sps0D_6_3_ok)) (sps0D_6_4_ok)) (sps0D_6_5_ok)
lemma finRem_6_0_ok : checkRemRowsFast 6 0 40 bsRem_6 sps0DM_6 finTUM_6 = true := finRem_6_0_d.down
lemma finRem_6_1_ok : checkRemRowsFast 6 40 38 bsRem_6 [] [] = true := finRem_6_1_d.down
lemma finTU_8_0_ok : OkTU finTU_8_0 := finTU_8_0_d.down
lemma finTU_8_1_ok : OkTU finTU_8_1 := finTU_8_1_d.down
lemma finTU_8_2_ok : OkTU finTU_8_2 := finTU_8_2_d.down
lemma finTU_8_3_ok : OkTU finTU_8_3 := finTU_8_3_d.down
lemma finTU_8_4_ok : OkTU finTU_8_4 := finTU_8_4_d.down
lemma finTU_8_5_ok : OkTU finTU_8_5 := finTU_8_5_d.down
lemma finTU_8_6_ok : OkTU finTU_8_6 := finTU_8_6_d.down
lemma finTU_8_7_ok : OkTU finTU_8_7 := finTU_8_7_d.down
lemma finTU_8_8_ok : OkTU finTU_8_8 := finTU_8_8_d.down
lemma finTU_8_9_ok : OkTU finTU_8_9 := finTU_8_9_d.down
lemma finTU_8_10_ok : OkTU finTU_8_10 := finTU_8_10_d.down
lemma finTU_8_11_ok : OkTU finTU_8_11 := finTU_8_11_d.down
lemma finTU_8_12_ok : OkTU finTU_8_12 := finTU_8_12_d.down
lemma finTU_8_13_ok : OkTU finTU_8_13 := finTU_8_13_d.down
lemma finTU_8_14_ok : OkTU finTU_8_14 := finTU_8_14_d.down
lemma finTU_8_15_ok : OkTU finTU_8_15 := finTU_8_15_d.down
lemma finTU_8_16_ok : OkTU finTU_8_16 := finTU_8_16_d.down
lemma finTU_8_17_ok : OkTU finTU_8_17 := finTU_8_17_d.down
lemma finTUM_8_ok : OkTU finTUM_8 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_8_0_ok) (finTU_8_1_ok)) (finTU_8_2_ok)) (finTU_8_3_ok)) (finTU_8_4_ok)) (finTU_8_5_ok)) (finTU_8_6_ok)) (finTU_8_7_ok)) (finTU_8_8_ok)) (finTU_8_9_ok)) (finTU_8_10_ok)) (finTU_8_11_ok)) (finTU_8_12_ok)) (finTU_8_13_ok)) (finTU_8_14_ok)) (finTU_8_15_ok)) (finTU_8_16_ok)) (finTU_8_17_ok)
lemma sps0D_8_0_ok : Ok0D sps0D_8_0 := sps0D_8_0_d.down
lemma sps0D_8_1_ok : Ok0D sps0D_8_1 := sps0D_8_1_d.down
lemma sps0D_8_2_ok : Ok0D sps0D_8_2 := sps0D_8_2_d.down
lemma sps0D_8_3_ok : Ok0D sps0D_8_3 := sps0D_8_3_d.down
lemma sps0D_8_4_ok : Ok0D sps0D_8_4 := sps0D_8_4_d.down
lemma sps0D_8_5_ok : Ok0D sps0D_8_5 := sps0D_8_5_d.down
lemma sps0D_8_6_ok : Ok0D sps0D_8_6 := sps0D_8_6_d.down
lemma sps0D_8_7_ok : Ok0D sps0D_8_7 := sps0D_8_7_d.down
lemma sps0D_8_8_ok : Ok0D sps0D_8_8 := sps0D_8_8_d.down
lemma sps0D_8_9_ok : Ok0D sps0D_8_9 := sps0D_8_9_d.down
lemma sps0D_8_10_ok : Ok0D sps0D_8_10 := sps0D_8_10_d.down
lemma sps0D_8_11_ok : Ok0D sps0D_8_11 := sps0D_8_11_d.down
lemma sps0D_8_12_ok : Ok0D sps0D_8_12 := sps0D_8_12_d.down
lemma sps0D_8_13_ok : Ok0D sps0D_8_13 := sps0D_8_13_d.down
lemma sps0D_8_14_ok : Ok0D sps0D_8_14 := sps0D_8_14_d.down
lemma sps0DM_8_ok : Ok0D sps0DM_8 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (sps0D_8_0_ok) (sps0D_8_1_ok)) (sps0D_8_2_ok)) (sps0D_8_3_ok)) (sps0D_8_4_ok)) (sps0D_8_5_ok)) (sps0D_8_6_ok)) (sps0D_8_7_ok)) (sps0D_8_8_ok)) (sps0D_8_9_ok)) (sps0D_8_10_ok)) (sps0D_8_11_ok)) (sps0D_8_12_ok)) (sps0D_8_13_ok)) (sps0D_8_14_ok)
lemma finRem_8_0_ok : checkRemRowsFast 8 0 40 bsRem_8 sps0DM_8 finTUM_8 = true := finRem_8_0_d.down
lemma finRem_8_1_ok : checkRemRowsFast 8 40 38 bsRem_8 [] [] = true := finRem_8_1_d.down
lemma finTU_10_0_ok : OkTU finTU_10_0 := finTU_10_0_d.down
lemma finTU_10_1_ok : OkTU finTU_10_1 := finTU_10_1_d.down
lemma finTU_10_2_ok : OkTU finTU_10_2 := finTU_10_2_d.down
lemma finTU_10_3_ok : OkTU finTU_10_3 := finTU_10_3_d.down
lemma finTU_10_4_ok : OkTU finTU_10_4 := finTU_10_4_d.down
lemma finTU_10_5_ok : OkTU finTU_10_5 := finTU_10_5_d.down
lemma finTU_10_6_ok : OkTU finTU_10_6 := finTU_10_6_d.down
lemma finTU_10_7_ok : OkTU finTU_10_7 := finTU_10_7_d.down
lemma finTU_10_8_ok : OkTU finTU_10_8 := finTU_10_8_d.down
lemma finTU_10_9_ok : OkTU finTU_10_9 := finTU_10_9_d.down
lemma finTU_10_10_ok : OkTU finTU_10_10 := finTU_10_10_d.down
lemma finTU_10_11_ok : OkTU finTU_10_11 := finTU_10_11_d.down
lemma finTU_10_12_ok : OkTU finTU_10_12 := finTU_10_12_d.down
lemma finTU_10_13_ok : OkTU finTU_10_13 := finTU_10_13_d.down
lemma finTU_10_14_ok : OkTU finTU_10_14 := finTU_10_14_d.down
lemma finTUM_10_ok : OkTU finTUM_10 := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (finTU_10_0_ok) (finTU_10_1_ok)) (finTU_10_2_ok)) (finTU_10_3_ok)) (finTU_10_4_ok)) (finTU_10_5_ok)) (finTU_10_6_ok)) (finTU_10_7_ok)) (finTU_10_8_ok)) (finTU_10_9_ok)) (finTU_10_10_ok)) (finTU_10_11_ok)) (finTU_10_12_ok)) (finTU_10_13_ok)) (finTU_10_14_ok)
lemma sps0D_10_0_ok : Ok0D sps0D_10_0 := sps0D_10_0_d.down
lemma sps0D_10_1_ok : Ok0D sps0D_10_1 := sps0D_10_1_d.down
lemma sps0D_10_2_ok : Ok0D sps0D_10_2 := sps0D_10_2_d.down
lemma sps0D_10_3_ok : Ok0D sps0D_10_3 := sps0D_10_3_d.down
lemma sps0D_10_4_ok : Ok0D sps0D_10_4 := sps0D_10_4_d.down
lemma sps0D_10_5_ok : Ok0D sps0D_10_5 := sps0D_10_5_d.down
lemma sps0D_10_6_ok : Ok0D sps0D_10_6 := sps0D_10_6_d.down
lemma sps0DM_10_ok : Ok0D sps0DM_10 := all_app (all_app (all_app (all_app (all_app (all_app (sps0D_10_0_ok) (sps0D_10_1_ok)) (sps0D_10_2_ok)) (sps0D_10_3_ok)) (sps0D_10_4_ok)) (sps0D_10_5_ok)) (sps0D_10_6_ok)
lemma finRem_10_0_ok : checkRemRowsFast 10 0 40 bsRem_10 sps0DM_10 finTUM_10 = true := finRem_10_0_d.down
lemma finRem_10_1_ok : checkRemRowsFast 10 40 38 bsRem_10 [] [] = true := finRem_10_1_d.down
lemma bsRem_1_ok : OkBS bsRem_1 := all_app (all_app bsH0_ok bsP_1_ok) bsE_1_ok
lemma bsRem_3_ok : OkBS bsRem_3 := all_app (all_app bsH0_ok bsP_3_ok) bsE_3_ok
lemma bsRem_4_ok : OkBS bsRem_4 := all_app (all_app bsH0_ok bsP_4_ok) bsE_4_ok
lemma bsRem_6_ok : OkBS bsRem_6 := all_app (all_app bsH0_ok bsP_6_ok) bsE_6_ok
lemma bsRem_8_ok : OkBS bsRem_8 := all_app (all_app bsH0_ok bsP_8_ok) bsE_8_ok
lemma bsRem_10_ok : OkBS bsRem_10 := all_app (all_app bsH0_ok bsP_10_ok) bsE_10_ok
lemma allBSTree_ok : allBSTree.all checkBandSpecFull = true := BTree.all_ofList (all_app (all_app (all_app (all_app (all_app (bsP_1_ok) (bsP_3_ok)) (bsP_4_ok)) (bsP_6_ok)) (bsP_8_ok)) (bsP_10_ok))

lemma solve_large_r (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ}
    (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1) (hr : 936 ≤ odd5.length)
    (hNotRC : ¬ InRC24 (c == 1) t3 odd5.length)
    (hNotSW : ¬ (c = 1 ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem : odd5.length % 12 = 1 ∨ odd5.length % 12 = 3 ∨ odd5.length % 12 = 4 ∨ odd5.length % 12 = 6 ∨ odd5.length % 12 = 8 ∨ odd5.length % 12 = 10) : CoreGoal c t3 odd5 := by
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
        have hr24_cases : r24 = 1 ∨ r24 = 13 ∨ r24 = 3 ∨ r24 = 15 ∨ r24 = 4 ∨ r24 = 16 ∨ r24 = 6 ∨ r24 = 18 ∨ r24 = 8 ∨ r24 = 20 ∨ r24 = 10 ∨ r24 = 22 := by omega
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
    (hrem : odd5.length % 12 = 1 ∨ odd5.length % 12 = 3 ∨ odd5.length % 12 = 4 ∨ odd5.length % 12 = 6 ∨ odd5.length % 12 = 8 ∨ odd5.length % 12 = 10) : CoreGoal c t3 odd5 := by
  have hhi : t3 < max (odd5.length + 36) (74 - odd5.length) := by
    by_contra hge
    have hbd := rc24PairTbl_bounds (c == 1) ((t3 + odd5.length) % 12)
    exact hNotRC ⟨by omega, by omega⟩
  rcases hrem with h | h | h | h | h | h
  · exact solve_fin_rem hC1 hC2 bsRem_1_ok sps0DM_1_ok finTUM_1_ok finRem_1_0_ok finRem_1_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_3_ok sps0DM_3_ok finTUM_3_ok finRem_3_0_ok finRem_3_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_4_ok sps0DM_4_ok finTUM_4_ok finRem_4_0_ok finRem_4_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_6_ok sps0DM_6_ok finTUM_6_ok finRem_6_0_ok finRem_6_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_8_ok sps0DM_8_ok finTUM_8_ok finRem_8_0_ok finRem_8_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  · exact solve_fin_rem hC1 hC2 bsRem_10_ok sps0DM_10_ok finTUM_10_ok finRem_10_0_ok finRem_10_1_ok hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h

theorem main_proof : OMA.R_arxiv_1908_11300_R2.H4 := by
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

theorem OMA.solution : OMA.R_arxiv_1908_11300_R2.H4 := HertzPicouleau.main_proof

