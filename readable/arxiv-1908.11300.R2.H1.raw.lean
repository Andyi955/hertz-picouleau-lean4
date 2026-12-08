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

/-- Dual State U'(k): active cycle `i` starts `(i + 1) → (M - 1 - i)`. -/
def HasDualStateU (ks_free ks_act : List ℕ) : Prop :=
  ∃ (h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i])
    (f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum),
    Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
    ∀ i : Fin ks_act.length,
      let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
      have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
        simpa [idx, List.getElem_append_right] using h2 i
      (f ⟨idx, ⟨0, by omega⟩⟩ : ℕ) = i.1 + 1 ∧
      (f ⟨idx, ⟨1, by omega⟩⟩ : ℕ) = (ks_free ++ ks_act).sum - 1 - i.1

def revRot (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : Fin n :=
  if h0 : j.1 = 0 then ⟨1, by omega⟩
  else if h1 : j.1 = 1 then ⟨0, by omega⟩
  else ⟨n + 1 - j.1, by omega⟩

lemma revRot_involutive (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    revRot n hn (revRot n hn j) = j := by
  ext
  unfold revRot
  by_cases h0 : j.1 = 0
  · simp [h0]
  · by_cases h1 : j.1 = 1
    · simp [h1]
    · have hj : 2 ≤ j.1 := by omega
      have hlt := j.2
      have hne0 : n + 1 - j.1 ≠ 0 := by omega
      have hne1 : n + 1 - j.1 ≠ 1 := by omega
      simp [h0, h1, hne0, hne1]
      omega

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

lemma finRotate_revRot (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    finRotate n (revRot n hn (finRotate n j)) = revRot n hn j := by
  have hjlt : j.1 < n := j.2
  have hrr : ∀ x : Fin n, (revRot n hn x : ℕ) =
      if x.1 = 0 then 1 else if x.1 = 1 then 0 else n + 1 - x.1 := by
    intro x; unfold revRot; split_ifs <;> rfl
  ext
  rw [finRotate_val_eq, hrr (finRotate n j), hrr j]
  by_cases hj0 : j.1 = 0
  · have h1 : (finRotate n j).1 = 1 := by rw [finRotate_val_eq]; simp [hj0, show 1 < n by omega]
    have h2 : (if (finRotate n j).1 = 0 then 1 else if (finRotate n j).1 = 1 then 0 else n + 1 - (finRotate n j).1) = 0 := by
      rw [h1]; simp
    rw [h2]; simp [hj0, show 1 < n by omega]
  · by_cases hlast : j.1 + 1 = n
    · have h1 : (finRotate n j).1 = 0 := by rw [finRotate_val_eq]; simp [show ¬ j.1 + 1 < n by omega]
      have h2 : (if (finRotate n j).1 = 0 then 1 else if (finRotate n j).1 = 1 then 0 else n + 1 - (finRotate n j).1) = 1 := by
        rw [h1]; simp
      rw [h2]
      by_cases hn2 : n = 2
      · have hj1 : j.1 = 1 := by omega
        simp [hj1, hn2]
      · have hj1 : j.1 ≠ 1 := by omega
        simp [hj0, hj1, show 2 < n by omega]; omega
    · by_cases hj1 : j.1 = 1
      · have h1 : (finRotate n j).1 = 2 := by rw [finRotate_val_eq]; simp [hj1, show 2 < n by omega]
        have h2 : (if (finRotate n j).1 = 0 then 1 else if (finRotate n j).1 = 1 then 0 else n + 1 - (finRotate n j).1) = n - 1 := by
          rw [h1]; simp
        rw [h2]; simp [hj1, show ¬ (n - 1 + 1 < n) by omega]
      · have h1 : (finRotate n j).1 = j.1 + 1 := by rw [finRotate_val_eq]; simp [show j.1 + 1 < n by omega]
        have h2 : (if (finRotate n j).1 = 0 then 1 else if (finRotate n j).1 = 1 then 0 else n + 1 - (finRotate n j).1) = n - j.1 := by
          rw [h1]; simp; omega
        rw [h2]; simp [hj0, hj1, show n - j.1 + 1 < n by omega]; omega

/-- Exact Reverse-Mirror Duality: Dual State U'(k) → State U(k). -/
lemma hasStateU_of_dual {ks_free ks_act : List ℕ}
    (hf2 : ∀ L ∈ ks_free, 2 ≤ L) (hd : HasDualStateU ks_free ks_act) :
    HasStateU ks_free ks_act := by
  rcases hd with ⟨h2, f, hf_inj, hact⟩
  have hall2 : ∀ c : Fin (ks_free ++ ks_act).length, 2 ≤ (ks_free ++ ks_act)[c] := by
    intro c
    by_cases hc : c.1 < ks_free.length
    · have hget : (ks_free ++ ks_act)[c] = ks_free[c.1] := List.getElem_append_left hc
      rw [hget]; exact hf2 _ (List.getElem_mem _)
    · have hc2 : c.1 - ks_free.length < ks_act.length := by have := c.2; simp at this; omega
      have hget : (ks_free ++ ks_act)[c] = ks_act[c.1 - ks_free.length] :=
        List.getElem_append_right (by omega)
      rw [hget]; exact h2 ⟨c.1 - ks_free.length, hc2⟩
  let M := (ks_free ++ ks_act).sum
  let eV : Vert (ks_free ++ ks_act) ≃ Vert (ks_free ++ ks_act) := {
    toFun := fun ⟨c, j⟩ => ⟨c, revRot _ (hall2 c) j⟩
    invFun := fun ⟨c, j⟩ => ⟨c, revRot _ (hall2 c) j⟩
    left_inv := fun ⟨c, j⟩ => by simp [revRot_involutive]
    right_inv := fun ⟨c, j⟩ => by simp [revRot_involutive]
  }
  let eM : Fin M ≃ Fin M := {
    toFun := fun x => ⟨M - 1 - x.1, by omega⟩
    invFun := fun x => ⟨M - 1 - x.1, by omega⟩
    left_inv := fun x => by ext; dsimp; omega
    right_inv := fun x => by ext; dsimp; omega
  }
  let f' : Vert (ks_free ++ ks_act) ≃ Fin M := eV.trans (f.trans eM)
  refine ⟨h2, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    dsimp only at hdiff
    have key : ∀ v : Vert (ks_free ++ ks_act),
        ((f' (next v) : ℕ) : ℤ) - (f' v : ℕ) =
        ((f (next (eV (next v))) : ℕ) : ℤ) - (f (eV (next v)) : ℕ) := by
      rintro ⟨c, j⟩
      have hnext : next (eV (next ⟨c, j⟩)) = eV ⟨c, j⟩ := by
        simp only [next, eV, Equiv.coe_fn_mk]
        exact congrArg (Sigma.mk c) (finRotate_revRot _ (hall2 c) j)
      rw [hnext]
      simp only [f', eM, Equiv.trans_apply, Equiv.coe_fn_mk]
      have b1 := (f (eV ⟨c, j⟩)).2
      have b2 := (f (eV (next ⟨c, j⟩))).2
      omega
    rw [key v₁, key v₂] at hdiff
    have h1 := eV.injective (hf_inj hdiff)
    rcases v₁ with ⟨c₁, j₁⟩; rcases v₂ with ⟨c₂, j₂⟩
    simp only [next, Sigma.mk.inj_iff] at h1
    rcases h1 with ⟨rfl, hj⟩
    rw [heq_eq_eq] at hj
    exact congrArg (Sigma.mk c₁) ((finRotate _).injective hj)
  · intro i
    let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
    have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
      simpa [idx, List.getElem_append_right] using h2 i
    rcases hact i with ⟨ha0, ha1⟩
    have hi_lt : i.1 + 1 < M := by
      have := (f ⟨idx, ⟨0, by omega⟩⟩).2
      omega
    constructor
    · simp only [f', eV, eM, Equiv.trans_apply, Equiv.coe_fn_mk, revRot, dite_true]
      rw [ha1]; omega
    · simp only [f', eV, eM, Equiv.trans_apply, Equiv.coe_fn_mk, revRot]
      simp only [Nat.one_ne_zero, dite_false, dite_true]
      rw [ha0]; omega

/-! ### Nat-Bitmask Kernel Verifier Soundness (`verifyTableBool` & `verifyTableUBool`) -/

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

-- ============================================================================
-- COMPACT STAGE 3.4: Even-x0 Regime C Engine (`step = 0` concrete 0D OR `step = 6` infinite!)
-- ============================================================================

def regCArcDiff (x1 y1 z1 x2 y2 z2 : ℕ → ℕ) (kind : Fin 6) (j : ℕ) : ℤ :=
  match kind.1 with
  | 0 => (y1 j : ℤ) - (x1 j : ℤ)
  | 1 => (z1 j : ℤ) - (y1 j : ℤ)
  | 2 => (x1 j : ℤ) - (z1 j : ℤ)
  | 3 => (y2 j : ℤ) - (x2 j : ℤ)
  | 4 => (z2 j : ℤ) - (y2 j : ℤ)
  | _ => (x2 j : ℤ) - (z2 j : ℤ)

structure RegCBase (ks_H : List ℕ) (p1 p2 L_H x0 : ℕ) where
  x1 : ℕ → ℕ
  y1 : ℕ → ℕ
  z1 : ℕ → ℕ
  x2 : ℕ → ℕ
  y2 : ℕ → ℕ
  z2 : ℕ → ℕ
  hp1_ge : 6 ≤ p1
  hp2_ge : 6 ≤ p2
  hx0_even : x0 % 2 = 0
  hx0_ge : p1 ≤ x0
  hx0_le : x0 + p2 ≤ 3 * p1 + 3 * p2 + ks_H.sum
  hLH_hi : L_H + ks_H.sum ≤ 3 * p1 + 3 * p2 + ks_H.sum
  hx2_eq : ∀ r < p2, x2 r = x0 + r
  hz2_eq : ∀ r < p2, z2 r = 3 * p1 + 3 * p2 + ks_H.sum - 1 - r
  reg : ℕ → Fin 7
  hreg_H  : ∀ u < ks_H.sum, reg (L_H + u) = 0
  hx1_lt  : ∀ j < p1, x1 j < 3 * p1 + 3 * p2 + ks_H.sum
  hx1_reg : ∀ j < p1, reg (x1 j) = 1
  hx1_inj : ∀ j1 < p1, ∀ j2 < p1, x1 j1 = x1 j2 → j1 = j2
  hy1_lt  : ∀ j < p1, y1 j < 3 * p1 + 3 * p2 + ks_H.sum
  hy1_reg : ∀ j < p1, reg (y1 j) = 2
  hy1_inj : ∀ j1 < p1, ∀ j2 < p1, y1 j1 = y1 j2 → j1 = j2
  hz1_lt  : ∀ j < p1, z1 j < 3 * p1 + 3 * p2 + ks_H.sum
  hz1_reg : ∀ j < p1, reg (z1 j) = 3
  hz1_inj : ∀ j1 < p1, ∀ j2 < p1, z1 j1 = z1 j2 → j1 = j2
  hx2_lt  : ∀ r < p2, x2 r < 3 * p1 + 3 * p2 + ks_H.sum
  hx2_reg : ∀ r < p2, reg (x2 r) = 4
  hy2_lt  : ∀ r < p2, y2 r < 3 * p1 + 3 * p2 + ks_H.sum
  hy2_reg : ∀ r < p2, reg (y2 r) = 5
  hy2_inj : ∀ r1 < p2, ∀ r2 < p2, y2 r1 = y2 r2 → r1 = r2
  hz2_lt  : ∀ r < p2, z2 r < 3 * p1 + 3 * p2 + ks_H.sum
  hz2_reg : ∀ r < p2, reg (z2 r) = 6
  harc_abs : ∀ (k : Fin 6) (j : ℕ), (k.1 < 3 → j < p1) → (3 ≤ k.1 → j < p2) →
    (ks_H.sum : ℤ) ≤ |regCArcDiff x1 y1 z1 x2 y2 z2 k j| ∧ regCArcDiff x1 y1 z1 x2 y2 z2 k j ≠ 0
  harc_inj : ∀ (k1 k2 : Fin 6) (j1 j2 : ℕ),
    (k1.1 < 3 → j1 < p1) → (3 ≤ k1.1 → j1 < p2) → (k2.1 < 3 → j2 < p1) → (3 ≤ k2.1 → j2 < p2) →
    regCArcDiff x1 y1 z1 x2 y2 z2 k1 j1 = regCArcDiff x1 y1 z1 x2 y2 z2 k2 j2 → k1 = k2 ∧ j1 = j2
  hneg_ge : ∀ (k : Fin 6) (j : ℕ), k.1 < 5 → (k.1 < 3 → j < p1) → (3 ≤ k.1 → j < p2) →
    -((3 * p1 + 3 * p2 + ks_H.sum - 1 - (p1 + p2) : ℕ) : ℤ) ≤ regCArcDiff x1 y1 z1 x2 y2 z2 k j

structure RegCBaseSpec where
  p1_0 : ℕ
  p2_0 : ℕ
  h : ℕ
  hs : ℕ
  s1 : Fin 4
  s2 : Fin 4
  step : ℕ := 6

def RegCBaseSpec.slotStartAff (sp : RegCBaseSpec) (bi : ℕ) : Aff3 :=
  let p1 : Aff3 := ⟨sp.p1_0, sp.step, 0⟩; let p2 : Aff3 := ⟨sp.p2_0, sp.step, 0⟩; let hA : Aff3 := aC sp.h
  let addH := fun (x : Aff3) (thr : ℕ) => if sp.hs ≤ thr then aAdd x hA else x
  match bi with
  | 0 => aC 0 | 1 => addH p1 1 | 2 => addH (aAdd p1 p2) 2
  | 3 => addH (aAdd p1 (aSc 2 p2)) 3 | 4 => addH (aAdd (aSc 2 p1) (aSc 2 p2)) 4
  | _ => addH (aAdd (aSc 3 p1) (aSc 2 p2)) 5

def RegCBaseSpec.buildTaggedPcs (sp : RegCBaseSpec) : Option (List (Fin 6 × SymPiece)) := do
  let p1 : Aff3 := ⟨sp.p1_0, sp.step, 0⟩; let p2 : Aff3 := ⟨sp.p2_0, sp.step, 0⟩
  let sub := fun pa pb => subAff pa pb 0 0 1 0 0 1 0
  let x1 := [⟨aC 0, p1, 1, sp.slotStartAff 0⟩]
  let z1 := [⟨aC 0, p1, -1, aAdd (sp.slotStartAff 3) (aSub p1 (aC 1))⟩]
  let qp1 ← symQueensAff p1 (sp.p1_0 % 6) (sp.p1_0 % 12) sp.s1
  let y1 := qp1.map fun q => ⟨q.lo, q.hi, q.sl, aAdd (sp.slotStartAff 4) q.off⟩
  let x2 := [⟨aC 0, p2, 1, sp.slotStartAff 1⟩]
  let z2 := [⟨aC 0, p2, -1, aAdd (sp.slotStartAff 5) (aSub p2 (aC 1))⟩]
  let qp2 ← symQueensAff p2 (sp.p2_0 % 6) (sp.p2_0 % 12) sp.s2
  let y2 := qp2.map fun q => ⟨q.lo, q.hi, q.sl, aAdd (sp.slotStartAff 2) q.off⟩
  let d0 ← sub y1 x1; let d1 ← sub z1 y1; let d2 ← sub x1 z1
  let d3 ← sub y2 x2; let d4 ← sub z2 y2; let d5 ← sub x2 z2
  some (d0.map (0, ·) ++ d1.map (1, ·) ++ d2.map (2, ·) ++ d3.map (3, ·) ++ d4.map (4, ·) ++ d5.map (5, ·))

def checkRegCBaseBool (sp : RegCBaseSpec) : Bool :=
  let pre :=
    decide (1 ≤ sp.hs) && decide (sp.hs ≤ 5) && decide (6 ≤ sp.p1_0) && decide (6 ≤ sp.p2_0) &&
    (decide (sp.step = 0) || decide (sp.step = 6)) &&
    (decide (sp.step = 0) || (decide (sp.p1_0 % 6 ≠ 2) && decide (sp.p1_0 % 6 ≠ 3) && decide (sp.p2_0 % 6 ≠ 2) && decide (sp.p2_0 % 6 ≠ 3))) &&
    (decide (sp.p1_0 % 6 ≠ 2) || decide (8 ≤ sp.p1_0)) && (decide (sp.p1_0 % 6 ≠ 3) || decide (9 ≤ sp.p1_0)) &&
    (decide (sp.p2_0 % 6 ≠ 2) || decide (8 ≤ sp.p2_0)) && (decide (sp.p2_0 % 6 ≠ 3) || decide (9 ≤ sp.p2_0)) &&
    decide ((if sp.hs ≤ 1 then sp.p1_0 + sp.h else sp.p1_0) % 2 = 0)
  if pre then match sp.buildTaggedPcs with | some tpcs => checkTrapezoidBool (tpcs.map Prod.snd) (aC sp.h) 0 0 1 0 0 1 0 | none => false
  else false

set_option maxHeartbeats 800000 in
lemma regCBase_of_check (sp : RegCBaseSpec) (hchk : checkRegCBaseBool sp = true)
    {ks_H : List ℕ} (hHsum : ks_H.sum = sp.h) (k : ℕ) :
    let p1 := sp.p1_0 + sp.step * k; let p2 := sp.p2_0 + sp.step * k
    let L_H := match sp.hs with | 1 => p1 | 2 => p1 + p2 | 3 => p1 + 2 * p2 | 4 => 2 * p1 + 2 * p2 | _ => 3 * p1 + 2 * p2
    let x0 := if sp.hs ≤ 1 then p1 + sp.h else p1
    Nonempty (RegCBase ks_H p1 p2 L_H x0) := by
  intro p1 p2 L_H x0; simp only [checkRegCBaseBool] at hchk
  generalize hpre_eq : (decide (1 ≤ sp.hs) && decide (sp.hs ≤ 5) && decide (6 ≤ sp.p1_0) && decide (6 ≤ sp.p2_0) &&
    (decide (sp.step = 0) || decide (sp.step = 6)) &&
    (decide (sp.step = 0) || (decide (sp.p1_0 % 6 ≠ 2) && decide (sp.p1_0 % 6 ≠ 3) && decide (sp.p2_0 % 6 ≠ 2) && decide (sp.p2_0 % 6 ≠ 3))) &&
    (decide (sp.p1_0 % 6 ≠ 2) || decide (8 ≤ sp.p1_0)) && (decide (sp.p1_0 % 6 ≠ 3) || decide (9 ≤ sp.p1_0)) &&
    (decide (sp.p2_0 % 6 ≠ 2) || decide (8 ≤ sp.p2_0)) && (decide (sp.p2_0 % 6 ≠ 3) || decide (9 ≤ sp.p2_0)) &&
    decide ((if sp.hs ≤ 1 then sp.p1_0 + sp.h else sp.p1_0) % 2 = 0)) = pre at hchk
  cases pre with
  | false => simp at hchk
  | true =>
    simp only [↓reduceIte] at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpre_eq
    rcases hpre_eq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhs1, hhs5⟩, hp10⟩, hp20⟩, hstep⟩, hst_pp⟩, hp1_8⟩, hp1_9⟩, hp2_8⟩, hp2_9⟩, hx0_0⟩
    cases htp : sp.buildTaggedPcs with | none => rw [htp] at hchk; cases hchk | some tpcs =>
    rw [htp] at hchk
    let st0 := 0; let st1 := p1 + (if sp.hs ≤ 1 then sp.h else 0); let st2 := p1 + p2 + (if sp.hs ≤ 2 then sp.h else 0)
    let st3 := p1 + 2 * p2 + (if sp.hs ≤ 3 then sp.h else 0); let st4 := 2 * p1 + 2 * p2 + (if sp.hs ≤ 4 then sp.h else 0)
    let st5 := 3 * p1 + 2 * p2 + (if sp.hs ≤ 5 then sp.h else 0)
    have hp1A : (⟨sp.p1_0, sp.step, 0⟩ : Aff3).eval (k : ℤ) 0 = (p1 : ℤ) := by simp only [Aff3.eval, p1]; push_cast; ring
    have hp2A : (⟨sp.p2_0, sp.step, 0⟩ : Aff3).eval (k : ℤ) 0 = (p2 : ℤ) := by simp only [Aff3.eval, p2]; push_cast; ring
    have hhA : (aC sp.h).eval (k : ℤ) 0 = (ks_H.sum : ℤ) := by simp only [Aff3.eval_aC, hHsum]
    have hst0 : (sp.slotStartAff 0).eval (k : ℤ) 0 = (st0 : ℤ) := by simp [RegCBaseSpec.slotStartAff, Aff3.eval_aC, st0]
    have hst1 : (sp.slotStartAff 1).eval (k : ℤ) 0 = (st1 : ℤ) := by simp only [RegCBaseSpec.slotStartAff, st1]; split_ifs <;> simp only [Aff3.eval_aAdd, Aff3.eval_aC, hp1A] <;> omega
    have hst2 : (sp.slotStartAff 2).eval (k : ℤ) 0 = (st2 : ℤ) := by simp only [RegCBaseSpec.slotStartAff, st2]; split_ifs <;> simp only [Aff3.eval_aAdd, Aff3.eval_aC, hp1A, hp2A] <;> omega
    have hst3 : (sp.slotStartAff 3).eval (k : ℤ) 0 = (st3 : ℤ) := by simp only [RegCBaseSpec.slotStartAff, st3]; split_ifs <;> simp only [Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hp1A, hp2A] <;> omega
    have hst4 : (sp.slotStartAff 4).eval (k : ℤ) 0 = (st4 : ℤ) := by simp only [RegCBaseSpec.slotStartAff, st4]; split_ifs <;> simp only [Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hp1A, hp2A] <;> omega
    have hst5 : (sp.slotStartAff 5).eval (k : ℤ) 0 = (st5 : ℤ) := by simp only [RegCBaseSpec.slotStartAff, st5, if_pos hhs5, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hp1A, hp2A]; omega
    let x1 : ℕ → ℕ := fun j => j; let y1 : ℕ → ℕ := fun j => st4 + queensSym p1 sp.s1 j; let z1 : ℕ → ℕ := fun j => st3 + (p1 - 1 - j)
    let x2 : ℕ → ℕ := fun r => st1 + r; let y2 : ℕ → ℕ := fun r => st2 + queensSym p2 sp.s2 r; let z2 : ℕ → ℕ := fun r => st5 + (p2 - 1 - r)
    have hp1_r6 : p1 % 6 = sp.p1_0 % 6 := by rcases hstep with h | h <;> simp only [p1, h] <;> omega
    have hp2_r6 : p2 % 6 = sp.p2_0 % 6 := by rcases hstep with h | h <;> simp only [p2, h] <;> omega
    have hp1_r12 : (p1 % 6 = 2 ∨ p1 % 6 = 3) → p1 % 12 = sp.p1_0 % 12 := fun h23 => by rcases hst_pp with hs0 | ⟨⟨⟨a, b⟩, _⟩, _⟩; simp [p1, hs0]; omega
    have hp2_r12 : (p2 % 6 = 2 ∨ p2 % 6 = 3) → p2 % 12 = sp.p2_0 % 12 := fun h23 => by rcases hst_pp with hs0 | ⟨⟨⟨_, _⟩, a⟩, b⟩; simp [p2, hs0]; omega
    have hp1_no2 : p1 % 6 = 2 → 8 ≤ p1 := fun h => by rcases hp1_8 with ha | hb <;> omega
    have hp1_no3 : p1 % 6 = 3 → 9 ≤ p1 := fun h => by rcases hp1_9 with ha | hb <;> omega
    have hp2_no2 : p2 % 6 = 2 → 8 ≤ p2 := fun h => by rcases hp2_8 with ha | hb <;> omega
    have hp2_no3 : p2 % 6 = 3 → 9 ≤ p2 := fun h => by rcases hp2_9 with ha | hb <;> omega
    have hq1_lt : ∀ j < p1, queensSym p1 sp.s1 j < p1 := fun j hj => queensSym_lt sp.s1 hp1_no2 hp1_no3 hj
    have hq2_lt : ∀ r < p2, queensSym p2 sp.s2 r < p2 := fun r hr => queensSym_lt sp.s2 hp2_no2 hp2_no3 hr
    have hq1_inj : ∀ j1 < p1, ∀ j2 < p1, queensSym p1 sp.s1 j1 = queensSym p1 sp.s1 j2 → j1 = j2 :=
      fun j1 h1 j2 h2 he => queensSym_inj sp.s1 hp1_no2 hp1_no3 h1 h2 he
    have hq2_inj : ∀ r1 < p2, ∀ r2 < p2, queensSym p2 sp.s2 r1 = queensSym p2 sp.s2 r2 → r1 = r2 :=
      fun r1 h1 r2 h2 he => queensSym_inj sp.s2 hp2_no2 hp2_no3 h1 h2 he
    let reg : ℕ → Fin 7 := fun v =>
      if v < p1 then 1 else if L_H ≤ v ∧ v < L_H + ks_H.sum then 0
      else if st1 ≤ v ∧ v < st1 + p2 then 4 else if st2 ≤ v ∧ v < st2 + p2 then 5
      else if st3 ≤ v ∧ v < st3 + p1 then 3 else if st4 ≤ v ∧ v < st4 + p1 then 2 else 6
    simp only [checkTrapezoidBool, Bool.and_eq_true, List.all_eq_true] at hchk
    have hqlo : (0 : ℤ) < 1 := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
    have hlo0 : (0 : ℤ) * (k : ℤ) + 0 ≤ 1 * (0 : ℤ) := by omega
    have hhi0 : (1 : ℤ) * (0 : ℤ) ≤ 0 * (k : ℤ) + 0 := by omega
    have hpc_snd : ∀ tp ∈ tpcs, 0 ≤ tp.2.lo.eval (k : ℤ) 0 ∧ 1 ≤ tp.2.hi.eval (k : ℤ) 0 - tp.2.lo.eval (k : ℤ) 0 ∧
        (tp.2.normSingleton.toAP (k : ℤ) 0).injectiveOn ∧ (tp.2.normSingleton.toAP (k : ℤ) 0).absGe ks_H.sum := fun tp htm =>
      checkPieceBool_sound hqlo hqlo hk0 hlo0 hhi0 hhA (hchk.1 tp.2 (List.mem_map.mpr ⟨tp, htm, rfl⟩))
    let apPcs : List (Fin 6 × APPiece) := tpcs.map fun tp => (tp.1, tp.2.normSingleton.toAP (k : ℤ) 0)
    have hap_sep : (apPcs.map Prod.snd).Pairwise APPiece.separated := by
      simpa [apPcs, List.map_map, Function.comp_def] using checkAllPairSepFast_sound_sym hqlo hqlo hk0 hlo0 hhi0
        (fun s hs => by rcases List.mem_map.mp hs with ⟨tp, htm, rfl⟩; exact ⟨(hpc_snd tp htm).1, (hpc_snd tp htm).2.1⟩) hchk.2
    simp only [RegCBaseSpec.buildTaggedPcs, bind, Option.bind] at htp
    rcases Option.bind_eq_some_iff.mp htp with ⟨qp1, hqp1, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨qp2, hqp2, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨pd0, hd0, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨pd1, hd1, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨pd2, hd2, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨pd3, hd3, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨pd4, hd4, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨pd5, hd5, htp⟩
    have htp_eq := Option.some.inj htp
    have hq1_cov := symQueensAff_cov hp1A hp1_r6 hp1_r12 hp1_no2 hp1_no3 (fun raw hr => symQueensRawAff_hi_le hp1A hp1_r6 hp1_r12 hp1_no2 hp1_no3 hr) hqp1
    have hq2_cov := symQueensAff_cov hp2A hp2_r6 hp2_r12 hp2_no2 hp2_no3 (fun raw hr => symQueensRawAff_hi_le hp2A hp2_r6 hp2_r12 hp2_no2 hp2_no3 hr) hqp2
    have hcx1 : SymCov [⟨aC 0, ⟨sp.p1_0, sp.step, 0⟩, 1, sp.slotStartAff 0⟩] (k : ℤ) 0 p1 (fun j => (x1 j : ℤ)) := fun j hj =>
      ⟨⟨aC 0, ⟨sp.p1_0, sp.step, 0⟩, 1, sp.slotStartAff 0⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1A]; omega, by dsimp only; rw [hst0]; simp [x1, st0]⟩
    have hcz1 : SymCov [⟨aC 0, ⟨sp.p1_0, sp.step, 0⟩, -1, aAdd (sp.slotStartAff 3) (aSub ⟨sp.p1_0, sp.step, 0⟩ (aC 1))⟩] (k : ℤ) 0 p1 (fun j => (z1 j : ℤ)) := fun j hj =>
      ⟨⟨aC 0, ⟨sp.p1_0, sp.step, 0⟩, -1, aAdd (sp.slotStartAff 3) (aSub ⟨sp.p1_0, sp.step, 0⟩ (aC 1))⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1A]; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hst3, hp1A]; simp only [z1]; omega⟩
    have hcy1 : SymCov (qp1.map fun q => ⟨q.lo, q.hi, q.sl, aAdd (sp.slotStartAff 4) q.off⟩) (k : ℤ) 0 p1 (fun j => (y1 j : ℤ)) := fun j hj => by
      rcases hq1_cov j hj with ⟨q, hqm, h0, hlo, hhi, hev⟩
      exact ⟨_, List.mem_map.mpr ⟨q, hqm, rfl⟩, h0, hlo, hhi, by dsimp only at hev ⊢; rw [Aff3.eval_aAdd, hst4]; simp only [y1]; omega⟩
    have hcx2 : SymCov [⟨aC 0, ⟨sp.p2_0, sp.step, 0⟩, 1, sp.slotStartAff 1⟩] (k : ℤ) 0 p2 (fun r => (x2 r : ℤ)) := fun r hr =>
      ⟨⟨aC 0, ⟨sp.p2_0, sp.step, 0⟩, 1, sp.slotStartAff 1⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2A]; omega, by dsimp only; rw [hst1]; simp only [x2]; omega⟩
    have hcz2 : SymCov [⟨aC 0, ⟨sp.p2_0, sp.step, 0⟩, -1, aAdd (sp.slotStartAff 5) (aSub ⟨sp.p2_0, sp.step, 0⟩ (aC 1))⟩] (k : ℤ) 0 p2 (fun r => (z2 r : ℤ)) := fun r hr =>
      ⟨⟨aC 0, ⟨sp.p2_0, sp.step, 0⟩, -1, aAdd (sp.slotStartAff 5) (aSub ⟨sp.p2_0, sp.step, 0⟩ (aC 1))⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2A]; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hst5, hp2A]; simp only [z2]; omega⟩
    have hcy2 : SymCov (qp2.map fun q => ⟨q.lo, q.hi, q.sl, aAdd (sp.slotStartAff 2) q.off⟩) (k : ℤ) 0 p2 (fun r => (y2 r : ℤ)) := fun r hr => by
      rcases hq2_cov r hr with ⟨q, hqm, h0, hlo, hhi, hev⟩
      exact ⟨_, List.mem_map.mpr ⟨q, hqm, rfl⟩, h0, hlo, hhi, by dsimp only at hev ⊢; rw [Aff3.eval_aAdd, hst2]; simp only [y2]; omega⟩
    have hcov_ap : ∀ (kd : Fin 6) (j : ℕ), (kd.1 < 3 → j < p1) → (3 ≤ kd.1 → j < p2) →
        ∃ idx : Fin apPcs.length, (apPcs[idx]).1 = kd ∧ (apPcs[idx]).2.lo ≤ j ∧ j < (apPcs[idx]).2.hi ∧
          regCArcDiff x1 y1 z1 x2 y2 z2 kd j = (apPcs[idx]).2.sl * (j : ℤ) + (apPcs[idx]).2.off := by
      have hlift : ∀ (kd : Fin 6) (sub : List SymPiece) (j : ℕ) (val : ℤ), (∀ s ∈ sub, (kd, s) ∈ tpcs) →
          (∃ s ∈ sub, 0 ≤ s.lo.eval (k : ℤ) 0 ∧ (s.lo.eval (k : ℤ) 0).toNat ≤ j ∧ j < (s.hi.eval (k : ℤ) 0).toNat ∧ val = s.sl * (j : ℤ) + s.off.eval (k : ℤ) 0) →
          ∃ idx : Fin apPcs.length, (apPcs[idx]).1 = kd ∧ (apPcs[idx]).2.lo ≤ j ∧ j < (apPcs[idx]).2.hi ∧
            val = (apPcs[idx]).2.sl * (j : ℤ) + (apPcs[idx]).2.off := fun kd sub j val hsub ⟨s, hsm, h0, hjlo, hjhi, hev⟩ => by
        rcases List.mem_iff_getElem.mp (hsub s hsm) with ⟨i, hi_lt, hget⟩
        have hbn := hpc_snd (kd, s) (hsub s hsm); have hnorm := SymPiece.normSingleton_eval hbn.1 hbn.2.1 hjlo hjhi
        exact ⟨⟨i, by simp [apPcs, hi_lt]⟩, by simp [apPcs, hget], by simp [apPcs, hget, SymPiece.toAP, hnorm.2.1, hjlo],
          by simp [apPcs, hget, SymPiece.toAP, hnorm.2.2, hjhi], by simp only [apPcs, List.getElem_map, Fin.getElem_fin, hget, SymPiece.toAP]; rw [hev, hnorm.1]⟩
      intro ⟨kv, hkv⟩ j h1k h2k; dsimp only at h1k h2k
      match kv with
      | 0 => exact hlift ⟨0, hkv⟩ pd0 j _ (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqlo hk0 hlo0 hhi0 hcy1 hcx1 hd0 j (h1k (by omega)))
      | 1 => exact hlift ⟨1, hkv⟩ pd1 j _ (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqlo hk0 hlo0 hhi0 hcz1 hcy1 hd1 j (h1k (by omega)))
      | 2 => exact hlift ⟨2, hkv⟩ pd2 j _ (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqlo hk0 hlo0 hhi0 hcx1 hcz1 hd2 j (h1k (by omega)))
      | 3 => exact hlift ⟨3, hkv⟩ pd3 j _ (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqlo hk0 hlo0 hhi0 hcy2 hcx2 hd3 j (h2k (by omega)))
      | 4 => exact hlift ⟨4, hkv⟩ pd4 j _ (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqlo hk0 hlo0 hhi0 hcz2 hcy2 hd4 j (h2k (by omega)))
      | 5 => exact hlift ⟨5, hkv⟩ pd5 j _ (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqlo hk0 hlo0 hhi0 hcx2 hcz2 hd5 j (h2k (by omega)))
      | n + 6 => omega
    have hhs_c : sp.hs = 1 ∨ sp.hs = 2 ∨ sp.hs = 3 ∨ sp.hs = 4 ∨ sp.hs = 5 := by omega
    have harc_abs_p : ∀ (kd : Fin 6) (j : ℕ), (kd.1 < 3 → j < p1) → (3 ≤ kd.1 → j < p2) →
        (ks_H.sum : ℤ) ≤ |regCArcDiff x1 y1 z1 x2 y2 z2 kd j| ∧ regCArcDiff x1 y1 z1 x2 y2 z2 kd j ≠ 0 := by
      intro kd j h1k h2k
      rcases hcov_ap kd j h1k h2k with ⟨idx, _, hlo, hhi, hev⟩
      rcases List.mem_map.mp (List.getElem_mem idx.2) with ⟨tp, htm, hteq⟩
      rw [hev]; exact APPiece.abs_ge_of_absGe (by simp only [Fin.getElem_fin]; rw [← congrArg Prod.snd hteq]; exact (hpc_snd tp htm).2.2.2) ⟨j, hlo, hhi, rfl⟩
    have harc_inj_p : ∀ (k1 k2 : Fin 6) (j1 j2 : ℕ),
        (k1.1 < 3 → j1 < p1) → (3 ≤ k1.1 → j1 < p2) → (k2.1 < 3 → j2 < p1) → (3 ≤ k2.1 → j2 < p2) →
        regCArcDiff x1 y1 z1 x2 y2 z2 k1 j1 = regCArcDiff x1 y1 z1 x2 y2 z2 k2 j2 → k1 = k2 ∧ j1 = j2 := by
      intro k1 k2 j1 j2 h11 h12 h21 h22 heq
      rcases hcov_ap k1 j1 h11 h12 with ⟨i1, hk1, hlo1, hhi1, hev1⟩
      rcases hcov_ap k2 j2 h21 h22 with ⟨i2, hk2, hlo2, hhi2, hev2⟩
      have hEqVal : (apPcs[i1]).2.sl * (j1 : ℤ) + (apPcs[i1]).2.off = (apPcs[i2]).2.sl * (j2 : ℤ) + (apPcs[i2]).2.off := by rw [← hev1, ← hev2, heq]
      have hi_eq := pair_idx_eq_of_pairwise_separated hap_sep ⟨j1, hlo1, hhi1, rfl⟩ ⟨j2, hlo2, hhi2, hEqVal⟩
      subst hi_eq; rcases List.mem_map.mp (List.getElem_mem i1.2) with ⟨tp, htm, hteq⟩
      exact ⟨hk1.symm.trans hk2, APPiece.index_eq_of_eval_eq (by simp only [Fin.getElem_fin]; rw [← congrArg Prod.snd hteq]; exact (hpc_snd tp htm).2.2.1) hlo1 hhi1 hlo2 hhi2 hEqVal⟩
    have hx0_ev : x0 % 2 = 0 := by rcases hstep with h | h <;> (dsimp only [x0, p1]; rw [h]; split_ifs at hx0_0 ⊢ <;> omega)
    clear hcov_ap hcy2 hcz2 hcx2 hcy1 hcz1 hcx1 hq2_cov hq1_cov htp_eq hap_sep apPcs hpc_snd hhi0 hlo0 hk0 hqlo hchk
      hhA hst5 hst4 hst3 hst2 hst1 hst0 hp2A hp1A hp2_r12 hp1_r12 hp2_r6 hp1_r6 hp2_no3 hp2_no2 hp1_no3 hp1_no2
      hx0_0 hp2_9 hp2_8 hp1_9 hp1_8 hst_pp hstep
    have hp1_6 : 6 ≤ p1 := by omega
    have hp2_6 : 6 ≤ p2 := by omega
    have hst_ord : p1 ≤ st1 ∧ st1 + p2 ≤ st2 ∧ st2 + p2 ≤ st3 ∧ st3 + p1 ≤ st4 ∧ st4 + p1 ≤ st5 ∧ st5 + p2 = 3 * p1 + 3 * p2 + ks_H.sum := by
      dsimp only [st1, st2, st3, st4, st5]; split_ifs <;> omega
    have hLH_disj : p1 ≤ L_H ∧ L_H + ks_H.sum ≤ 3 * p1 + 3 * p2 + ks_H.sum ∧
        (L_H + ks_H.sum ≤ st1 ∨ st1 + p2 ≤ L_H) ∧ (L_H + ks_H.sum ≤ st2 ∨ st2 + p2 ≤ L_H) ∧
        (L_H + ks_H.sum ≤ st3 ∨ st3 + p1 ≤ L_H) ∧ (L_H + ks_H.sum ≤ st4 ∨ st4 + p1 ≤ L_H) ∧
        (L_H + ks_H.sum ≤ st5 ∨ st5 + p2 ≤ L_H) := by
      dsimp only [L_H, st1, st2, st3, st4, st5]
      rcases hhs_c with h | h | h | h | h <;> (simp only [h, Nat.reduceLeDiff, ↓reduceIte]; omega)
    have hst5_eq : st5 = 3 * p1 + 2 * p2 + sp.h := by dsimp only [st5]; rw [if_pos hhs5]
    have hst1_eq : st1 = x0 := by dsimp only [st1, x0]; split_ifs <;> omega
    refine ⟨{
      x1 := x1, y1 := y1, z1 := z1, x2 := x2, y2 := y2, z2 := z2,
      hp1_ge := hp1_6, hp2_ge := hp2_6, hx0_even := hx0_ev,
      hx0_ge := by omega, hx0_le := by omega, hLH_hi := hLH_disj.2.1,
      hx2_eq := fun r hr => by dsimp only [x2]; rw [hst1_eq],
      hz2_eq := fun r hr => by dsimp only [z2]; rw [hst5_eq]; omega,
      reg := reg,
      hreg_H := fun u hu => by dsimp only [reg]; rw [if_neg (by omega), if_pos (by omega)],
      hx1_lt := fun j hj => by dsimp only [x1]; omega,
      hx1_reg := fun j hj => by dsimp only [reg, x1]; rw [if_pos hj],
      hx1_inj := fun _ _ _ _ h => h,
      hy1_lt := fun j hj => by have := hq1_lt j hj; dsimp only [y1]; omega,
      hy1_reg := fun j hj => by have := hq1_lt j hj; dsimp only [reg, y1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)],
      hy1_inj := fun j1 h1 j2 h2 he => hq1_inj j1 h1 j2 h2 (by dsimp only [y1] at he; omega),
      hz1_lt := fun j hj => by dsimp only [z1]; omega,
      hz1_reg := fun j hj => by dsimp only [reg, z1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)],
      hz1_inj := fun j1 h1 j2 h2 he => by dsimp only [z1] at he; omega,
      hx2_lt := fun r hr => by dsimp only [x2]; omega,
      hx2_reg := fun r hr => by dsimp only [reg, x2]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)],
      hy2_lt := fun r hr => by have := hq2_lt r hr; dsimp only [y2]; omega,
      hy2_reg := fun r hr => by have := hq2_lt r hr; dsimp only [reg, y2]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)],
      hy2_inj := fun r1 h1 r2 h2 he => hq2_inj r1 h1 r2 h2 (by dsimp only [y2] at he; omega),
      hz2_lt := fun r hr => by dsimp only [z2]; omega,
      hz2_reg := fun r hr => by dsimp only [reg, z2]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)],
      harc_abs := harc_abs_p, harc_inj := harc_inj_p,
      hneg_ge := fun ⟨kv, hkv⟩ j hlt5 h1k h2k => by
        dsimp only at hlt5 h1k h2k
        match kv with
        | 0 => have := hq1_lt j (h1k (by omega)); simp only [regCArcDiff, x1, y1]; omega
        | 1 => have := hq1_lt j (h1k (by omega)); simp only [regCArcDiff, y1, z1]; omega
        | 2 => have := h1k (by omega); simp only [regCArcDiff, x1, z1]; omega
        | 3 => have := hq2_lt j (h2k (by omega)); simp only [regCArcDiff, x2, y2]; omega
        | 4 => have := hq2_lt j (h2k (by omega)); simp only [regCArcDiff, y2, z2]; omega
        | n + 5 => omega
    }⟩

-- ============================================================================
-- COMPACT STAGE 3.4B: Unified RegC Generic Stretch + 6 Formulas + solve_odd5
-- ============================================================================

lemma cast_vert_next {ks₁ ks₂ : List ℕ} (h : ks₁ = ks₂) (v : Vert ks₁) :
    Equiv.cast (congrArg Vert h) (next v) = next (Equiv.cast (congrArg Vert h) v) := by
  subst h; rfl

lemma cast_vert_coords {ks₁ ks₂ : List ℕ} (h : ks₁ = ks₂) (v : Vert ks₁) :
    (Equiv.cast (congrArg Vert h) v).1.1 = v.1.1 ∧
    (Equiv.cast (congrArg Vert h) v).2.1 = v.2.1 := by
  subst h; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1200000 in
/-- **UNIFIED GENERIC STRETCH ASSEMBLER** (powers `toGDL`, `stretch_k1`, `stretch_k2`, `stretch_s1_l7`, `stretch_s1_l9`). -/
lemma RegCBase.stretch_generic {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H)
    (K s : ℕ) (hs_le : s ≤ p2) (perm : Fin p2 ≃ Fin p2)
    (os : List ℕ) (hos_len : os.length = s)
    (hos_ge5 : ∀ i (hi : i < os.length), 5 ≤ os[i]'hi)
    (hos_sum : os.sum = 3 * s + 2 * K)
    (extV : ℕ → ℕ → ℕ)
    (hext_rng : ∀ i (hi : i < s) p, p < os[i]'(by omega) → p ≠ 2 → p ≠ 3 → p ≠ 4 →
      extV i p < K ∨ (3 * p1 + 3 * p2 + ks_H.sum + K ≤ extV i p ∧ extV i p < 3 * p1 + 3 * p2 + ks_H.sum + 2 * K))
    (hext_inj : ∀ i₁ (h₁ : i₁ < s) p₁, p₁ < os[i₁]'(by omega) → p₁ ≠ 2 → p₁ ≠ 3 → p₁ ≠ 4 →
      ∀ i₂ (h₂ : i₂ < s) p₂, p₂ < os[i₂]'(by omega) → p₂ ≠ 2 → p₂ ≠ 3 → p₂ ≠ 4 →
      extV i₁ p₁ = extV i₂ p₂ → i₁ = i₂ ∧ p₁ = p₂)
    (hout_diff :
      let N0 := 3 * p1 + 3 * p2 + ks_H.sum
      let valAt := fun (i : ℕ) (hi : i < s) (p : ℕ) =>
        if p = 2 then K + B.x2 (perm ⟨i, by omega⟩).1
        else if p = 3 then K + B.y2 (perm ⟨i, by omega⟩).1
        else if p = 4 then K + B.z2 (perm ⟨i, by omega⟩).1
        else extV i p
      let oDiff := fun (i : ℕ) (hi : i < s) (p : ℕ) =>
        let L := os[i]'(by omega)
        (valAt i hi ((p + 1) % L) : ℤ) - (valAt i hi p : ℤ)
      (∀ i₁ (h₁ : i₁ < s) p₁, p₁ < os[i₁]'(by omega) → p₁ ≠ 2 → p₁ ≠ 3 →
        ∀ i₂ (h₂ : i₂ < s) p₂, p₂ < os[i₂]'(by omega) → p₂ ≠ 2 → p₂ ≠ 3 →
        oDiff i₁ h₁ p₁ = oDiff i₂ h₂ p₂ → i₁ = i₂ ∧ p₁ = p₂) ∧
      (∀ i (hi : i < s) p, p < os[i]'(by omega) → p ≠ 2 → p ≠ 3 →
        (oDiff i hi p > (N0 - 1 : ℕ) ∨
         oDiff i hi p < -((N0 - 1 - (p1 + p2) : ℕ) : ℤ)) ∧
        (∀ u (_hu : s ≤ u) (hu2 : u < p2),
          oDiff i hi p ≠ (B.x2 (perm ⟨u, hu2⟩).1 : ℤ) - (B.z2 (perm ⟨u, hu2⟩).1 : ℤ)))) :
    let ks' := ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ os
    let nH := ks_H.length; let nf3 := p1 + (p2 - s)
    let gVal : Vert ks' → ℕ := fun v =>
      if h1 : v.1.1 < nH then
        K + L_H + (hG.choose ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by
          have hv2 := v.2.2; simp only [Fin.getElem_fin] at hv2 ⊢
          have hL : ks'[v.1.1]'v.1.2 = ks_H[v.1.1]'h1 := by
            simp only [ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
          omega⟩⟩ : ℕ)
      else if h2 : v.1.1 < nH + nf3 then
        let idx := v.1.1 - nH
        if hidx : idx < p1 then K + (if v.2.1 = 0 then B.x1 idx else if v.2.1 = 1 then B.y1 idx else B.z1 idx)
        else let r := (perm ⟨s + (idx - p1), by dsimp only [idx, nf3] at h2 hidx ⊢; omega⟩).1
          K + (if v.2.1 = 0 then B.x2 r else if v.2.1 = 1 then B.y2 r else B.z2 r)
      else
        let i := v.1.1 - (nH + nf3)
        if v.2.1 = 2 then K + B.x2 (perm ⟨i, by have := v.1.2; simp [ks', hos_len] at this; omega⟩).1
        else if v.2.1 = 3 then K + B.y2 (perm ⟨i, by have := v.1.2; simp [ks', hos_len] at this; omega⟩).1
        else if v.2.1 = 4 then K + B.z2 (perm ⟨i, by have := v.1.2; simp [ks', hos_len] at this; omega⟩).1
        else extV i v.2.1
    ∃ f : Vert ks' ≃ Fin ks'.sum, (∀ v, (f v : ℕ) = gVal v) ∧
      Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) := by
  intro ks' nH nf3 gVal
  let fH := hG.choose; have hfH_inj := hG.choose_spec
  let h := ks_H.sum; let N0 := 3 * p1 + 3 * p2 + h; let M := N0 + 2 * K
  have hsum : ks'.sum = M := by
    simp only [ks', M, N0, h, List.sum_append, List.sum_replicate, smul_eq_mul, hos_sum]; omega
  have hlen_ks' : ks'.length = nH + nf3 + s := by
    simp only [ks', nH, nf3, List.length_append, List.length_replicate, hos_len]
  have hks_H : ∀ c (hc : c < nH), ks'[c]'(by omega) = ks_H[c]'hc := fun c hc => by
    simp only [ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hc]
  have hks_3 : ∀ c (h1 : ¬ c < nH) (h2 : c < nH + nf3), ks'[c]'(by omega) = 3 := fun c h1 h2 => by
    simp only [ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega), List.getElem_replicate]
  have hks_os : ∀ c (h2 : ¬ c < nH + nf3) (hc : c < ks'.length), ks'[c]'hc = os[c - (nH + nf3)]'(by omega) := fun c h2 hc => by
    simp only [ks']; rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp [nH, nf3]
  have hgVal_lt : ∀ v : Vert ks', gVal v < M := by
    intro v; have hv1 := v.1.2; have hv2 := v.2.2; dsimp only [gVal]
    by_cases h1 : v.1.1 < nH
    · rw [dif_pos h1]; have hlt : (fH ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by have hL := hks_H v.1.1 h1; simp only [Fin.getElem_fin] at hv2 ⊢; omega⟩⟩ : ℕ) < h := (fH _).2
      have := B.hLH_hi; omega
    · rw [dif_neg h1]; by_cases h2 : v.1.1 < nH + nf3
      · rw [dif_pos h2]; by_cases hp : v.1.1 - nH < p1
        · rw [dif_pos hp]; split_ifs
          · have := B.hx1_lt _ hp; omega
          · have := B.hy1_lt _ hp; omega
          · have := B.hz1_lt _ hp; omega
        · rw [dif_neg hp]; have hr := (perm ⟨s + (v.1.1 - nH - p1), by omega⟩).2; split_ifs
          · have := B.hx2_lt _ hr; omega
          · have := B.hy2_lt _ hr; omega
          · have := B.hz2_lt _ hr; omega
      · rw [dif_neg h2]; have hi : v.1.1 - (nH + nf3) < s := by omega
        have hr := (perm ⟨v.1.1 - (nH + nf3), by omega⟩).2
        have hlv : v.2.1 < os[v.1.1 - (nH + nf3)]'(by omega) := by
          have := hks_os v.1.1 h2 hv1; simp only [Fin.getElem_fin] at hv2; omega
        split_ifs with p2' p3' p4'
        · have := B.hx2_lt _ hr; omega
        · have := B.hy2_lt _ hr; omega
        · have := B.hz2_lt _ hr; omega
        · rcases hext_rng _ hi v.2.1 hlv p2' p3' p4' with hlt | ⟨_, hlt⟩ <;> omega
  let regM : ℕ → ℕ := fun x => if x < K ∨ N0 + K ≤ x then 0 else 1 + (B.reg (x - K)).1
  let vTag : Vert ks' → ℕ := fun v =>
    if v.1.1 < nH then 1
    else if v.1.1 < nH + nf3 then
      if v.1.1 - nH < p1 then (if v.2.1 = 0 then 2 else if v.2.1 = 1 then 3 else 4)
      else (if v.2.1 = 0 then 5 else if v.2.1 = 1 then 6 else 7)
    else if v.2.1 = 2 then 5 else if v.2.1 = 3 then 6 else if v.2.1 = 4 then 7 else 0
  have hreg_in : ∀ x, x < N0 → regM (K + x) = 1 + (B.reg x).1 := fun x hx => by
    dsimp only [regM]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hreg_eq : ∀ v : Vert ks', regM (gVal v) = vTag v := by
    intro v; have hv1 := v.1.2; have hv2 := v.2.2; dsimp only [gVal, vTag]
    by_cases h1 : v.1.1 < nH
    · rw [dif_pos h1, if_pos h1]
      have hf : (fH ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by have hL := hks_H v.1.1 h1; simp only [Fin.getElem_fin] at hv2 ⊢; omega⟩⟩ : ℕ) < h := (fH _).2
      have := B.hLH_hi; rw [Nat.add_assoc, hreg_in _ (by omega), B.hreg_H _ hf]; rfl
    · rw [dif_neg h1, if_neg h1]; by_cases h2 : v.1.1 < nH + nf3
      · rw [dif_pos h2, if_pos h2]; by_cases hp : v.1.1 - nH < p1
        · rw [dif_pos hp, if_pos hp]
          by_cases q0 : v.2.1 = 0
          · rw [if_pos q0, if_pos q0, hreg_in _ (B.hx1_lt _ hp), B.hx1_reg _ hp]; rfl
          · rw [if_neg q0, if_neg q0]; by_cases q1 : v.2.1 = 1
            · rw [if_pos q1, if_pos q1, hreg_in _ (B.hy1_lt _ hp), B.hy1_reg _ hp]; rfl
            · rw [if_neg q1, if_neg q1, hreg_in _ (B.hz1_lt _ hp), B.hz1_reg _ hp]; rfl
        · rw [dif_neg hp, if_neg hp]; have hr := (perm ⟨s + (v.1.1 - nH - p1), by omega⟩).2
          by_cases q0 : v.2.1 = 0
          · rw [if_pos q0, if_pos q0, hreg_in _ (B.hx2_lt _ hr), B.hx2_reg _ hr]; rfl
          · rw [if_neg q0, if_neg q0]; by_cases q1 : v.2.1 = 1
            · rw [if_pos q1, if_pos q1, hreg_in _ (B.hy2_lt _ hr), B.hy2_reg _ hr]; rfl
            · rw [if_neg q1, if_neg q1, hreg_in _ (B.hz2_lt _ hr), B.hz2_reg _ hr]; rfl
      · rw [dif_neg h2, if_neg h2]; have hi : v.1.1 - (nH + nf3) < s := by omega
        have hr := (perm ⟨v.1.1 - (nH + nf3), by omega⟩).2
        have hlv : v.2.1 < os[v.1.1 - (nH + nf3)]'(by omega) := by
          have := hks_os v.1.1 h2 hv1; simp only [Fin.getElem_fin] at hv2; omega
        by_cases q2 : v.2.1 = 2
        · rw [if_pos q2, if_pos q2, hreg_in _ (B.hx2_lt _ hr), B.hx2_reg _ hr]; rfl
        · rw [if_neg q2, if_neg q2]; by_cases q3 : v.2.1 = 3
          · rw [if_pos q3, if_pos q3, hreg_in _ (B.hy2_lt _ hr), B.hy2_reg _ hr]; rfl
          · rw [if_neg q3, if_neg q3]; by_cases q4 : v.2.1 = 4
            · rw [if_pos q4, if_pos q4, hreg_in _ (B.hz2_lt _ hr), B.hz2_reg _ hr]; rfl
            · rw [if_neg q4, if_neg q4]; dsimp only [regM]
              rcases hext_rng _ hi v.2.1 hlv q2 q3 q4 with hlt | ⟨hge, _⟩
              · rw [if_pos (Or.inl hlt)]
              · rw [if_pos (Or.inr hge)]
  have hgVal_inj : Function.Injective gVal := by
    refine inj_of_tag gVal vTag regM hreg_eq ?_
    intro v₁ v₂ htag heq
    have hv1 := v₁.1.2; have hv2 := v₂.1.2; have hp1v := v₁.2.2; have hp2v := v₂.2.2
    have hperm_eq : ∀ {a b : ℕ} (ha : a < p2) (hb : b < p2),
        (perm ⟨a, ha⟩).1 = (perm ⟨b, hb⟩).1 → a = b := fun ha hb h =>
      congrArg Fin.val (perm.injective (Fin.ext h))
    dsimp only [vTag] at htag; dsimp only [gVal] at heq
    by_cases h1 : v₁.1.1 < nH <;> by_cases k1 : v₂.1.1 < nH
    · rw [dif_pos h1, dif_pos k1] at heq
      let u₁ : Vert ks_H := ⟨⟨v₁.1.1, h1⟩, ⟨v₁.2.1, by have hL := hks_H v₁.1.1 h1; simp only [Fin.getElem_fin] at hp1v ⊢; omega⟩⟩
      let u₂ : Vert ks_H := ⟨⟨v₂.1.1, k1⟩, ⟨v₂.2.1, by have hL := hks_H v₂.1.1 k1; simp only [Fin.getElem_fin] at hp2v ⊢; omega⟩⟩
      change K + L_H + (fH u₁ : ℕ) = K + L_H + (fH u₂ : ℕ) at heq
      have hu : u₁ = u₂ := fH.injective (Fin.ext (by omega))
      exact vert_ext (congrArg (fun x => x.1.1) hu) (congrArg (fun x => x.2.1) hu)
    · rw [if_pos h1, if_neg k1] at htag; split_ifs at htag <;> omega
    · rw [if_neg h1, if_pos k1] at htag; split_ifs at htag <;> omega
    · rw [dif_neg h1, dif_neg k1] at heq; rw [if_neg h1, if_neg k1] at htag
      by_cases h2 : v₁.1.1 < nH + nf3 <;> by_cases k2 : v₂.1.1 < nH + nf3
      · rw [dif_pos h2, dif_pos k2] at heq; rw [if_pos h2, if_pos k2] at htag
        have hl1 := hks_3 v₁.1.1 h1 h2; have hl2 := hks_3 v₂.1.1 k1 k2; simp only [Fin.getElem_fin] at hp1v hp2v
        by_cases hp1' : v₁.1.1 - nH < p1 <;> by_cases hp2' : v₂.1.1 - nH < p1
        · rw [dif_pos hp1', dif_pos hp2'] at heq; rw [if_pos hp1', if_pos hp2'] at htag; split_ifs at heq htag <;> try omega
          · have := B.hx1_inj _ hp1' _ hp2' (by omega); exact vert_ext (by omega) (by omega)
          · have := B.hy1_inj _ hp1' _ hp2' (by omega); exact vert_ext (by omega) (by omega)
          · have := B.hz1_inj _ hp1' _ hp2' (by omega); exact vert_ext (by omega) (by omega)
        · rw [if_pos hp1', if_neg hp2'] at htag; split_ifs at htag <;> omega
        · rw [if_neg hp1', if_pos hp2'] at htag; split_ifs at htag <;> omega
        · rw [dif_neg hp1', dif_neg hp2'] at heq; rw [if_neg hp1', if_neg hp2'] at htag
          have ha : s + (v₁.1.1 - nH - p1) < p2 := by omega
          have hb : s + (v₂.1.1 - nH - p1) < p2 := by omega
          have hra := (perm ⟨_, ha⟩).2; have hrb := (perm ⟨_, hb⟩).2
          split_ifs at heq htag <;> try omega
          · have := B.hx2_eq _ hra; have := B.hx2_eq _ hrb; have := hperm_eq ha hb (by omega); exact vert_ext (by omega) (by omega)
          · have := B.hy2_inj _ hra _ hrb (by omega); have := hperm_eq ha hb this; exact vert_ext (by omega) (by omega)
          · have := B.hz2_eq _ hra; have := B.hz2_eq _ hrb; have := hperm_eq ha hb (by omega); exact vert_ext (by omega) (by omega)
      · rw [dif_pos h2, dif_neg k2] at heq; rw [if_pos h2, if_neg k2] at htag
        by_cases hp1' : v₁.1.1 - nH < p1
        · rw [if_pos hp1'] at htag; split_ifs at htag <;> omega
        · rw [dif_neg hp1'] at heq; rw [if_neg hp1'] at htag
          have ha : s + (v₁.1.1 - nH - p1) < p2 := by omega
          have hb : v₂.1.1 - (nH + nf3) < p2 := by omega
          have hra := (perm ⟨_, ha⟩).2; have hrb := (perm ⟨_, hb⟩).2
          split_ifs at heq htag <;> try omega
          · have := B.hx2_eq _ hra; have := B.hx2_eq _ hrb; have := hperm_eq ha hb (by omega); omega
          · have := B.hy2_inj _ hra _ hrb (by omega); have := hperm_eq ha hb this; omega
          · have := B.hz2_eq _ hra; have := B.hz2_eq _ hrb; have := hperm_eq ha hb (by omega); omega
      · rw [dif_neg h2, dif_pos k2] at heq; rw [if_neg h2, if_pos k2] at htag
        by_cases hp2' : v₂.1.1 - nH < p1
        · rw [if_pos hp2'] at htag; split_ifs at htag <;> omega
        · rw [dif_neg hp2'] at heq; rw [if_neg hp2'] at htag
          have ha : v₁.1.1 - (nH + nf3) < p2 := by omega
          have hb : s + (v₂.1.1 - nH - p1) < p2 := by omega
          have hra := (perm ⟨_, ha⟩).2; have hrb := (perm ⟨_, hb⟩).2
          split_ifs at heq htag <;> try omega
          · have := B.hx2_eq _ hra; have := B.hx2_eq _ hrb; have := hperm_eq ha hb (by omega); omega
          · have := B.hy2_inj _ hra _ hrb (by omega); have := hperm_eq ha hb this; omega
          · have := B.hz2_eq _ hra; have := B.hz2_eq _ hrb; have := hperm_eq ha hb (by omega); omega
      · rw [dif_neg h2, dif_neg k2] at heq; rw [if_neg h2, if_neg k2] at htag
        have hi1 : v₁.1.1 - (nH + nf3) < s := by omega
        have hi2 : v₂.1.1 - (nH + nf3) < s := by omega
        have ha : v₁.1.1 - (nH + nf3) < p2 := by omega
        have hb : v₂.1.1 - (nH + nf3) < p2 := by omega
        have hra := (perm ⟨_, ha⟩).2; have hrb := (perm ⟨_, hb⟩).2
        have hlv1 : v₁.2.1 < os[v₁.1.1 - (nH + nf3)]'(by omega) := by have := hks_os v₁.1.1 h2 hv1; simp only [Fin.getElem_fin] at hp1v; omega
        have hlv2 : v₂.2.1 < os[v₂.1.1 - (nH + nf3)]'(by omega) := by have := hks_os v₂.1.1 k2 hv2; simp only [Fin.getElem_fin] at hp2v; omega
        split_ifs at heq htag <;> try omega
        · have := B.hx2_eq _ hra; have := B.hx2_eq _ hrb; have := hperm_eq ha hb (by omega); exact vert_ext (by omega) (by omega)
        · have := B.hy2_inj _ hra _ hrb (by omega); have := hperm_eq ha hb this; exact vert_ext (by omega) (by omega)
        · have := B.hz2_eq _ hra; have := B.hz2_eq _ hrb; have := hperm_eq ha hb (by omega); exact vert_ext (by omega) (by omega)
        · have ⟨hi_eq, hp_eq⟩ := hext_inj _ hi1 _ hlv1 (by omega) (by omega) (by omega) _ hi2 _ hlv2 (by omega) (by omega) (by omega) heq
          exact vert_ext (by omega) hp_eq
  have harc : ∀ v : Vert ks',
      (∃ u : Vert ks_H, v.1.1 = u.1.1 ∧ v.2.1 = u.2.1 ∧
        ((gVal (next v) : ℕ) : ℤ) - (gVal v : ℕ) = ((fH (next u) : ℕ) : ℤ) - (fH u : ℕ)) ∨
      (∃ (kd : Fin 6) (j : ℕ),
        (kd.1 < 3 → j < p1 ∧ v.1.1 = nH + j ∧ v.2.1 = kd.1) ∧
        (3 ≤ kd.1 → ∃ u : Fin p2, j = (perm u).1 ∧
          ((s ≤ u.1 ∧ v.1.1 = nH + p1 + (u.1 - s) ∧ v.2.1 = kd.1 - 3) ∨
           (u.1 < s ∧ kd.1 < 5 ∧ v.1.1 = nH + nf3 + u.1 ∧ v.2.1 = kd.1 - 1))) ∧
        ((gVal (next v) : ℕ) : ℤ) - (gVal v : ℕ) = regCArcDiff B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j) ∨
      (∃ h2 : ¬ v.1.1 < nH + nf3, v.2.1 ≠ 2 ∧ v.2.1 ≠ 3 ∧
        let i := v.1.1 - (nH + nf3); let hi : i < s := by have := v.1.2; omega
        let L := os[i]'(by omega)
        let valAt := fun p => if p = 2 then K + B.x2 (perm ⟨i, by omega⟩).1
          else if p = 3 then K + B.y2 (perm ⟨i, by omega⟩).1
          else if p = 4 then K + B.z2 (perm ⟨i, by omega⟩).1 else extV i p
        v.2.1 < L ∧ ((gVal (next v) : ℕ) : ℤ) - (gVal v : ℕ) = (valAt ((v.2.1 + 1) % L) : ℤ) - (valAt v.2.1 : ℤ)) := by
    intro v; have hv1 := v.1.2; have hv2 := v.2.2
    have hnv_val : (next v).2.1 = (v.2.1 + 1) % ks'[v.1.1]'v.1.2 := by
      dsimp only [next]; rw [finRotate_val_eq]
      simp only [Fin.getElem_fin] at hv2 ⊢
      split_ifs with hlt
      · exact (Nat.mod_eq_of_lt hlt).symm
      · have : v.2.1 + 1 = ks'[v.1.1]'v.1.2 := by omega
        rw [this, Nat.mod_self]
    by_cases h1 : v.1.1 < nH
    · left
      have hL := hks_H v.1.1 h1; simp only [Fin.getElem_fin] at hv2
      let u : Vert ks_H := ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by simp only [Fin.getElem_fin]; omega⟩⟩
      refine ⟨u, rfl, rfl, ?_⟩
      have hnxt2 : (next v).2.1 = (next u).2.1 := by
        have hu2 := u.2.2; simp only [Fin.getElem_fin] at hu2
        rw [hnv_val, hL]; dsimp only [next]; rw [finRotate_val_eq]; simp only [Fin.getElem_fin]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : u.2.1 + 1 = ks_H[u.1.1]'u.1.2 := by omega
          rw [show v.2.1 = u.2.1 from rfl, this, Nat.mod_self]
      have hg1 : gVal v = K + L_H + (fH u : ℕ) := by dsimp only [gVal]; rw [dif_pos h1]
      have hg2 : gVal (next v) = K + L_H + (fH (next u) : ℕ) := by
        dsimp only [gVal]; rw [dif_pos (show (next v).1.1 < nH from h1)]
        have hu_eq : (⟨⟨(next v).1.1, h1⟩, ⟨(next v).2.1, by
            have hv2' := (next v).2.2; simp only [Fin.getElem_fin] at hv2' ⊢
            have hL' : ks'[(next v).1.1]'(next v).1.2 = ks_H[(next v).1.1]'h1 := hks_H (next v).1.1 h1
            omega⟩⟩ : Vert ks_H) = next u := vert_ext rfl hnxt2
        rw [hu_eq]
      rw [hg1, hg2]; push_cast; ring
    · by_cases h2 : v.1.1 < nH + nf3
      · right; left
        have hL := hks_3 v.1.1 h1 h2; simp only [Fin.getElem_fin] at hv2
        have hv2_3 : v.2.1 < 3 := by omega
        have hnv_c : (next v).1.1 = v.1.1 := rfl
        have hnv_p : (next v).2.1 = (v.2.1 + 1) % 3 := by rw [hnv_val, hL]
        by_cases hp : v.1.1 - nH < p1
        · refine ⟨⟨v.2.1, by omega⟩, v.1.1 - nH, fun _ => ⟨hp, by omega, rfl⟩, fun h => by dsimp only at h; omega, ?_⟩
          have hg : ∀ w : Vert ks', w.1.1 = v.1.1 →
              gVal w = K + (if w.2.1 = 0 then B.x1 (v.1.1 - nH) else if w.2.1 = 1 then B.y1 (v.1.1 - nH) else B.z1 (v.1.1 - nH)) := fun w hw => by
            dsimp only [gVal]; rw [dif_neg (by omega), dif_pos (by omega), dif_pos (by omega), hw]
          rw [hg v rfl, hg (next v) hnv_c, hnv_p]
          have : v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 := by omega
          rcases this with vp | vp | vp <;> simp [vp, regCArcDiff]
        · let u : Fin p2 := ⟨s + (v.1.1 - nH - p1), by omega⟩
          refine ⟨⟨3 + v.2.1, by omega⟩, (perm u).1, fun h => by dsimp only at h; omega, fun _ => ⟨u, rfl, Or.inl ⟨by dsimp only [u]; omega, by dsimp only [u]; omega, by dsimp only; omega⟩⟩, ?_⟩
          have hg : ∀ w : Vert ks', w.1.1 = v.1.1 →
              gVal w = K + (if w.2.1 = 0 then B.x2 (perm u).1 else if w.2.1 = 1 then B.y2 (perm u).1 else B.z2 (perm u).1) := fun w hw => by
            dsimp only [gVal]; rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]; simp only [hw, u]
          rw [hg v rfl, hg (next v) hnv_c, hnv_p]
          have : v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 := by omega
          rcases this with vp | vp | vp <;> simp [vp, regCArcDiff]
      · have hi : v.1.1 - (nH + nf3) < s := by omega
        have hL := hks_os v.1.1 h2 hv1; simp only [Fin.getElem_fin] at hv2
        have hL5 : 5 ≤ os[v.1.1 - (nH + nf3)]'(by omega) := hos_ge5 _ (by omega)
        have hnv_c : (next v).1.1 = v.1.1 := rfl
        have hnv_p : (next v).2.1 = (v.2.1 + 1) % os[v.1.1 - (nH + nf3)]'(by omega) := by rw [hnv_val, hL]
        have hg : ∀ w : Vert ks', w.1.1 = v.1.1 →
            gVal w = (if w.2.1 = 2 then K + B.x2 (perm ⟨v.1.1 - (nH + nf3), by omega⟩).1
              else if w.2.1 = 3 then K + B.y2 (perm ⟨v.1.1 - (nH + nf3), by omega⟩).1
              else if w.2.1 = 4 then K + B.z2 (perm ⟨v.1.1 - (nH + nf3), by omega⟩).1
              else extV (v.1.1 - (nH + nf3)) w.2.1) := fun w hw => by
          dsimp only [gVal]; rw [dif_neg (by omega), dif_neg (by omega)]; simp only [hw]
        by_cases vp2 : v.2.1 = 2
        · right; left; let u : Fin p2 := ⟨v.1.1 - (nH + nf3), by omega⟩
          refine ⟨⟨3, by decide⟩, (perm u).1, fun h => by dsimp only at h; omega, fun _ => ⟨u, rfl, Or.inr ⟨by dsimp only [u]; omega, by decide, by dsimp only [u]; omega, by dsimp only; omega⟩⟩, ?_⟩
          rw [hg v rfl, hg (next v) hnv_c, hnv_p, vp2, Nat.mod_eq_of_lt (by omega)]; simp [regCArcDiff, u]
        · by_cases vp3 : v.2.1 = 3
          · right; left; let u : Fin p2 := ⟨v.1.1 - (nH + nf3), by omega⟩
            refine ⟨⟨4, by decide⟩, (perm u).1, fun h => by dsimp only at h; omega, fun _ => ⟨u, rfl, Or.inr ⟨by dsimp only [u]; omega, by decide, by dsimp only [u]; omega, by dsimp only; omega⟩⟩, ?_⟩
            rw [hg v rfl, hg (next v) hnv_c, hnv_p, vp3, Nat.mod_eq_of_lt (by omega)]; simp [regCArcDiff, u]
          · right; right
            refine ⟨h2, vp2, vp3, by omega, ?_⟩
            rw [hg v rfl, hg (next v) hnv_c, hnv_p]
  have hdiff_inj : Function.Injective (fun v : Vert ks' => ((gVal (next v) : ℕ) : ℤ) - (gVal v : ℕ)) := by
    intro v₁ v₂ heq; dsimp only [] at heq
    have hH_bnd : ∀ u : Vert ks_H, |((fH (next u) : ℕ) : ℤ) - (fH u : ℕ)| < (h : ℤ) := fun u => by
      have h1 := (fH u).2; have h2 := (fH (next u)).2; rw [abs_lt]; constructor <;> omega
    have hbase_bnd : ∀ (kd : Fin 6) (j : ℕ), (kd.1 < 3 → j < p1) → (3 ≤ kd.1 → j < p2) →
        (h : ℤ) ≤ |regCArcDiff B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j| ∧
        regCArcDiff B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j ≤ (N0 - 1 : ℕ) ∧
        (kd.1 < 5 → -((N0 - 1 - (p1 + p2) : ℕ) : ℤ) ≤ regCArcDiff B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j) := by
      intro kd j hlt1 hlt2
      have ha := B.harc_abs kd j hlt1 hlt2
      refine ⟨ha.1, ?_, fun h5 => B.hneg_ge kd j h5 hlt1 hlt2⟩
      fin_cases kd <;> simp only [regCArcDiff]
      · have := B.hy1_lt j (hlt1 (by decide)); omega
      · have := B.hz1_lt j (hlt1 (by decide)); omega
      · have := B.hx1_lt j (hlt1 (by decide)); omega
      · have := B.hy2_lt j (hlt2 (by decide)); omega
      · have := B.hz2_lt j (hlt2 (by decide)); omega
      · have := B.hx2_lt j (hlt2 (by decide)); omega
    rcases harc v₁ with ⟨u₁, hu1c, hu1p, hd1⟩ | ⟨kd1, j1, h1a, h1b, hd1⟩ | ⟨h1o, p1n2, p1n3, hlv1, hd1⟩ <;>
    rcases harc v₂ with ⟨u₂, hu2c, hu2p, hd2⟩ | ⟨kd2, j2, h2a, h2b, hd2⟩ | ⟨h2o, p2n2, p2n3, hlv2, hd2⟩
    · rw [hd1, hd2] at heq; have hu := hfH_inj heq
      exact vert_ext (by rw [hu1c, hu2c, hu]) (by rw [hu1p, hu2p, hu])
    · rw [hd1, hd2] at heq
      have hlt1 : kd2.1 < 3 → j2 < p1 := fun h => (h2a h).1
      have hlt2 : 3 ≤ kd2.1 → j2 < p2 := fun h => by rcases h2b h with ⟨u, rfl, _⟩; exact (perm u).2
      have h1 := hH_bnd u₁; have h2 := (hbase_bnd kd2 j2 hlt1 hlt2).1; rw [abs_lt] at h1; rw [le_abs] at h2; dsimp only [h] at h1 h2; omega
    · rw [hd1, hd2] at heq; have h1 := hH_bnd u₁
      have ho := (hout_diff.2 (v₂.1.1 - (nH + nf3)) (by have := v₂.1.2; omega) v₂.2.1 hlv2 p2n2 p2n3).1
      dsimp only [] at ho; rw [← heq] at ho
      have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; rw [abs_lt] at h1; dsimp only [N0, h] at h1 ho; rcases ho with ho | ho <;> omega
    · rw [hd1, hd2] at heq
      have hlt1 : kd1.1 < 3 → j1 < p1 := fun h => (h1a h).1
      have hlt2 : 3 ≤ kd1.1 → j1 < p2 := fun h => by rcases h1b h with ⟨u, rfl, _⟩; exact (perm u).2
      have h2 := hH_bnd u₂; have h1 := (hbase_bnd kd1 j1 hlt1 hlt2).1; rw [abs_lt] at h2; rw [le_abs] at h1; dsimp only [h] at h1 h2; omega
    · rw [hd1, hd2] at heq
      have hlt1a : kd1.1 < 3 → j1 < p1 := fun h => (h1a h).1
      have hlt1b : 3 ≤ kd1.1 → j1 < p2 := fun h => by rcases h1b h with ⟨u, rfl, _⟩; exact (perm u).2
      have hlt2a : kd2.1 < 3 → j2 < p1 := fun h => (h2a h).1
      have hlt2b : 3 ≤ kd2.1 → j2 < p2 := fun h => by rcases h2b h with ⟨u, rfl, _⟩; exact (perm u).2
      have ⟨hkdeq, hjeq⟩ := B.harc_inj kd1 kd2 j1 j2 hlt1a hlt1b hlt2a hlt2b heq
      subst hkdeq; subst hjeq
      by_cases h3 : kd1.1 < 3
      · have ⟨_, hc1, hp1⟩ := h1a h3; have ⟨_, hc2, hp2⟩ := h2a h3; exact vert_ext (by omega) (by omega)
      · rcases h1b (by omega) with ⟨u1, hu1, hc1 | hc1⟩ <;> rcases h2b (by omega) with ⟨u2, hu2, hc2 | hc2⟩
        · have hu_eq : u1 = u2 := perm.injective (Fin.ext (by omega)); subst hu_eq; exact vert_ext (by omega) (by omega)
        · have hu_eq : u1 = u2 := perm.injective (Fin.ext (by omega)); subst hu_eq; omega
        · have hu_eq : u1 = u2 := perm.injective (Fin.ext (by omega)); subst hu_eq; omega
        · have hu_eq : u1 = u2 := perm.injective (Fin.ext (by omega)); subst hu_eq; exact vert_ext (by omega) (by omega)
    · rw [hd1, hd2] at heq
      have hlt1a : kd1.1 < 3 → j1 < p1 := fun h => (h1a h).1
      have hlt1b : 3 ≤ kd1.1 → j1 < p2 := fun h => by rcases h1b h with ⟨u, rfl, _⟩; exact (perm u).2
      have hb := hbase_bnd kd1 j1 hlt1a hlt1b
      have ho := hout_diff.2 (v₂.1.1 - (nH + nf3)) (by have := v₂.1.2; omega) v₂.2.1 hlv2 p2n2 p2n3
      dsimp only [] at ho
      by_cases h5 : kd1.1 < 5
      · have hneg := hb.2.2 h5; have ho1 := ho.1; rw [← heq] at ho1; rcases ho1 with ho1 | ho1 <;> (dsimp only [N0, h] at hb hneg ho1 ⊢; omega)
      · have hkd5 : kd1 = ⟨5, by decide⟩ := Fin.ext (by have := kd1.2; dsimp only; omega)
        rcases h1b (by omega) with ⟨u, rfl, ⟨hus, _, _⟩ | ⟨_, hlt5, _, _⟩⟩
        · have hne := ho.2 u.1 hus u.2; rw [hkd5] at heq; simp only [regCArcDiff] at heq; exact absurd heq.symm hne
        · omega
    · rw [hd1, hd2] at heq; have h2 := hH_bnd u₂
      have ho := (hout_diff.2 (v₁.1.1 - (nH + nf3)) (by have := v₁.1.2; omega) v₁.2.1 hlv1 p1n2 p1n3).1
      dsimp only [] at ho; rw [heq] at ho
      have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; rw [abs_lt] at h2; dsimp only [N0, h] at h2 ho; rcases ho with ho | ho <;> omega
    · rw [hd1, hd2] at heq
      have hlt2a : kd2.1 < 3 → j2 < p1 := fun h => (h2a h).1
      have hlt2b : 3 ≤ kd2.1 → j2 < p2 := fun h => by rcases h2b h with ⟨u, rfl, _⟩; exact (perm u).2
      have hb := hbase_bnd kd2 j2 hlt2a hlt2b
      have ho := hout_diff.2 (v₁.1.1 - (nH + nf3)) (by have := v₁.1.2; omega) v₁.2.1 hlv1 p1n2 p1n3
      dsimp only [] at ho
      by_cases h5 : kd2.1 < 5
      · have hneg := hb.2.2 h5; have ho1 := ho.1; rw [heq] at ho1; rcases ho1 with ho1 | ho1 <;> (dsimp only [N0, h] at hb hneg ho1 ⊢; omega)
      · have hkd5 : kd2 = ⟨5, by decide⟩ := Fin.ext (by have := kd2.2; dsimp only; omega)
        rcases h2b (by omega) with ⟨u, rfl, ⟨hus, _, _⟩ | ⟨_, hlt5, _, _⟩⟩
        · have hne := ho.2 u.1 hus u.2; rw [hkd5] at heq; simp only [regCArcDiff] at heq; exact absurd heq hne
        · omega
    · rw [hd1, hd2] at heq
      have ⟨hi_eq, hp_eq⟩ := hout_diff.1 (v₁.1.1 - (nH + nf3)) (by have := v₁.1.2; omega) v₁.2.1 hlv1 p1n2 p1n3
        (v₂.1.1 - (nH + nf3)) (by have := v₂.1.2; omega) v₂.2.1 hlv2 p2n2 p2n3 heq
      exact vert_ext (by omega) hp_eq
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hsum]; exact hgVal_lt v⟩
  have hcard : Fintype.card (Vert ks') = Fintype.card (Fin ks'.sum) := by rw [card_vert_eq_sum, Fintype.card_fin]
  refine ⟨Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr
    ⟨fun _ _ h => hgVal_inj (congrArg Fin.val h), hcard⟩), fun v => rfl, ?_⟩
  intro v₁ v₂ he; exact hdiff_inj (by simpa [gFin] using he)

def shiftSQ (p2 s q : ℕ) (hq : q ≤ s) (hs : s ≤ p2) : Fin p2 ≃ Fin p2 where
  toFun x :=
    if h1 : x.1 < s - q then ⟨q + x.1, by omega⟩
    else if h2 : x.1 < s then ⟨x.1 - (s - q), by omega⟩
    else x
  invFun x :=
    if h1 : x.1 < q then ⟨s - q + x.1, by omega⟩
    else if h2 : x.1 < s then ⟨x.1 - q, by omega⟩
    else x
  left_inv x := by
    ext; by_cases h1 : x.1 < s - q
    · simp only [dif_pos h1, dif_neg (by omega : ¬ q + x.1 < q), dif_pos (by omega : q + x.1 < s)]; omega
    · by_cases h2 : x.1 < s
      · simp only [dif_neg h1, dif_pos h2, dif_pos (by omega : x.1 - (s - q) < q)]; omega
      · simp only [dif_neg h1, dif_neg (by omega : ¬ x.1 < q), dif_neg (by omega : ¬ x.1 < s)]
  right_inv x := by
    ext; by_cases h1 : x.1 < q
    · simp only [dif_pos h1, dif_neg (by omega : ¬ s - q + x.1 < s - q), dif_pos (by omega : s - q + x.1 < s)]; omega
    · by_cases h2 : x.1 < s
      · simp only [dif_neg h1, dif_pos h2, dif_pos (by omega : x.1 - q < s - q)]; omega
      · simp only [dif_neg h1, dif_neg (by omega : ¬ x.1 < s - q), dif_neg (by omega : ¬ x.1 < s)]

lemma RegCBase.toGDL {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) :
    HasCycleGDL (ks_H ++ List.replicate (p1 + p2) 3) := by
  have ⟨f, _, hinj⟩ := B.stretch_generic hG 0 0 (Nat.zero_le _) (Equiv.refl _) [] rfl
    (fun _ h => by simp at h) (by simp) (fun _ _ => 0)
    (fun _ h => by omega) (fun _ h => by omega)
    ⟨fun _ h => by omega, fun _ h => by omega⟩
  have hks : ks_H ++ List.replicate (p1 + (p2 - 0)) 3 ++ [] = ks_H ++ List.replicate (p1 + p2) 3 := by simp
  rw [← hks]; exact ⟨f, hinj⟩

set_option maxHeartbeats 2400000 in
lemma RegCBase.stretch_k1 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H)
    (s q : ℕ) (hq_le : q ≤ s) (hs_le : s ≤ p2) (Bo To : ℕ → ℕ)
    (hBo_rng : ∀ r < s, 1 ≤ Bo r ∧ Bo r ≤ s) (hTo_rng : ∀ r < s, 1 ≤ To r ∧ To r ≤ s)
    (hBo_inj : ∀ r1 < s, ∀ r2 < s, Bo r1 = Bo r2 → r1 = r2)
    (hTo_inj : ∀ r1 < s, ∀ r2 < s, To r1 = To r2 → r1 = r2)
    (hAct : ∀ r < q, Bo r = s - r ∧ To r = s - 1 - r)
    (hbt_inj : ∀ r1 < s, ∀ r2 < s, Bo r1 + To r1 = Bo r2 + To r2 → r1 = r2)
    (hzb_inj : ∀ r1 < s, ∀ r2 < s, (r1 : ℤ) - (Bo r1 : ℤ) = (r2 : ℤ) - (Bo r2 : ℤ) → r1 = r2)
    (htx_inj : ∀ r1 < s, ∀ r2 < s, (r1 : ℤ) - (To r1 : ℤ) = (r2 : ℤ) - (To r2 : ℤ) → r1 = r2)
    (hzb_tx  : ∀ r1 < s, ∀ r2 < s, (r1 : ℤ) - (Bo r1 : ℤ) ≠ (x0 : ℤ) + (r2 : ℤ) - (To r2 : ℤ))
    (htx_hi  : ∀ r < s, (x0 : ℤ) + (r : ℤ) - (To r : ℤ) < ((p1 + p2 : ℕ) : ℤ))
    (htx_u   : ∀ r < s, (r : ℤ) - (To r : ℤ) < 2 * (s : ℤ)) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) (List.replicate q 5) := by
  let N0 := 3 * p1 + 3 * p2 + ks_H.sum
  let perm := shiftSQ p2 s q hq_le hs_le
  let rOf : ℕ → ℕ := fun i => if i < s - q then q + i else i - (s - q)
  have hperm_lt : ∀ i (hi : i < s), (perm ⟨i, by omega⟩).1 = rOf i := fun i hi => by
    dsimp only [perm, shiftSQ, Equiv.coe_fn_mk, rOf]
    by_cases h1 : i < s - q
    · rw [dif_pos h1, if_pos h1]
    · rw [dif_neg h1, dif_pos hi, if_neg h1]
  have hrOf_lt : ∀ i < s, rOf i < s := fun i hi => by dsimp only [rOf]; split_ifs <;> omega
  have hrOf_inj : ∀ i1 < s, ∀ i2 < s, rOf i1 = rOf i2 → i1 = i2 := fun i1 h1 i2 h2 he => by
    dsimp only [rOf] at he; split_ifs at he <;> omega
  have hperm_ge : ∀ u (hu : s ≤ u) (hu2 : u < p2), (perm ⟨u, hu2⟩).1 = u := fun u hu hu2 => by
    dsimp only [perm, shiftSQ, Equiv.coe_fn_mk]; rw [dif_neg (by omega), dif_neg (by omega)]
  let os := List.replicate (s - q) 5 ++ List.replicate q 5
  have hos_eq : os = List.replicate s 5 := by dsimp only [os]; rw [← List.replicate_add, show s - q + q = s by omega]
  have hos_len : os.length = s := by rw [hos_eq, List.length_replicate]
  have hos_el : ∀ i (hi : i < os.length), os[i]'hi = 5 := fun i hi => by simp [hos_eq]
  let extV : ℕ → ℕ → ℕ := fun i p => if p = 0 then s - Bo (rOf i) else N0 + s - 1 + To (rOf i)
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge
  have ⟨f, hf_val, hf_inj⟩ := B.stretch_generic hG s s hs_le perm os hos_len
    (fun i hi => by rw [hos_el i hi]) (by rw [hos_eq, List.sum_replicate, smul_eq_mul]; omega) extV
    (fun i hi p hp p2' p3' p4' => by
      rw [hos_el i (by omega)] at hp; have := hBo_rng _ (hrOf_lt i hi); have := hTo_rng _ (hrOf_lt i hi)
      dsimp only [extV]; split_ifs <;> omega)
    (fun i1 h1 p1' hp1' a1 b1 c1 i2 h2 p2' hp2' a2 b2 c2 he => by
      rw [hos_el i1 (by omega)] at hp1'; rw [hos_el i2 (by omega)] at hp2'
      have := hBo_rng _ (hrOf_lt i1 h1); have := hTo_rng _ (hrOf_lt i1 h1)
      have := hBo_rng _ (hrOf_lt i2 h2); have := hTo_rng _ (hrOf_lt i2 h2)
      dsimp only [extV] at he; split_ifs at he <;> try omega
      · exact ⟨hrOf_inj i1 h1 i2 h2 (hBo_inj _ (hrOf_lt i1 h1) _ (hrOf_lt i2 h2) (by omega)), by omega⟩
      · exact ⟨hrOf_inj i1 h1 i2 h2 (hTo_inj _ (hrOf_lt i1 h1) _ (hrOf_lt i2 h2) (by omega)), by omega⟩)
    (by
      have hd : ∀ i (hi : i < s) p, p < os[i]'(by omega) → p ≠ 2 → p ≠ 3 →
          ((if (p + 1) % os[i]'(by omega) = 2 then s + B.x2 (perm ⟨i, by omega⟩).1
            else if (p + 1) % os[i]'(by omega) = 3 then s + B.y2 (perm ⟨i, by omega⟩).1
            else if (p + 1) % os[i]'(by omega) = 4 then s + B.z2 (perm ⟨i, by omega⟩).1
            else extV i ((p + 1) % os[i]'(by omega)) : ℕ) : ℤ) -
          ((if p = 2 then s + B.x2 (perm ⟨i, by omega⟩).1
            else if p = 3 then s + B.y2 (perm ⟨i, by omega⟩).1
            else if p = 4 then s + B.z2 (perm ⟨i, by omega⟩).1 else extV i p : ℕ) : ℤ) =
          if p = 0 then ((N0 - 1 : ℕ) : ℤ) + (Bo (rOf i) : ℤ) + (To (rOf i) : ℤ)
          else if p = 1 then -((N0 - 1 : ℕ) : ℤ) + (x0 : ℤ) + (rOf i : ℤ) - (To (rOf i) : ℤ)
          else -((N0 - 1 : ℕ) : ℤ) + (rOf i : ℤ) - (Bo (rOf i) : ℤ) := by
        intro i hi p hp p2' p3'; rw [hos_el i (by omega)] at hp ⊢
        have hr := hrOf_lt i hi; have hpm := hperm_lt i hi
        have hx := B.hx2_eq (rOf i) (by omega); have hz := B.hz2_eq (rOf i) (by omega)
        have := hBo_rng _ hr; have := hTo_rng _ hr
        have hp_c : p = 0 ∨ p = 1 ∨ p = 4 := by omega
        rcases hp_c with rfl | rfl | rfl <;>
          simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, hpm, extV, hx, hz] <;> dsimp only [N0] <;> omega
      constructor
      · intro i1 h1 p1' hp1' a1 b1 i2 h2 p2' hp2' a2 b2 he
        dsimp only [] at he; rw [hd i1 h1 p1' hp1' a1 b1, hd i2 h2 p2' hp2' a2 b2] at he
        rw [hos_el i1 (by omega)] at hp1'; rw [hos_el i2 (by omega)] at hp2'
        have r1 := hrOf_lt i1 h1; have r2 := hrOf_lt i2 h2
        have := hBo_rng _ r1; have := hTo_rng _ r1; have := hBo_rng _ r2; have := hTo_rng _ r2
        have h1_hi := htx_hi _ r1; have h2_hi := htx_hi _ r2
        split_ifs at he <;> try omega
        · exact ⟨hrOf_inj i1 h1 i2 h2 (hbt_inj _ r1 _ r2 (by omega)), by omega⟩
        · exact ⟨hrOf_inj i1 h1 i2 h2 (htx_inj _ r1 _ r2 (by omega)), by omega⟩
        · exact absurd (by omega) (hzb_tx _ r2 _ r1)
        · exact absurd (by omega) (hzb_tx _ r1 _ r2)
        · exact ⟨hrOf_inj i1 h1 i2 h2 (hzb_inj _ r1 _ r2 (by omega)), by omega⟩
      · intro i hi p hp p2' p3'; dsimp only []; rw [hd i hi p hp p2' p3']
        rw [hos_el i (by omega)] at hp; have hr := hrOf_lt i hi
        have := hBo_rng _ hr; have := hTo_rng _ hr; have hhi := htx_hi _ hr; have htu := htx_u _ hr
        constructor
        · split_ifs <;> dsimp only [N0] <;> omega
        · intro u hu hu2; rw [hperm_ge u hu hu2, B.hx2_eq u hu2, B.hz2_eq u hu2]; split_ifs <;> dsimp only [N0] <;> omega)
  have hks_eq : ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ os =
      (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) ++ List.replicate q 5 := by
    simp [os]
  have hsum_eq : ((ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) ++ List.replicate q 5).sum =
      N0 + 2 * s := by simp [N0, smul_eq_mul]; omega
  let f' := Equiv.trans (Equiv.cast (congrArg Vert hks_eq.symm))
    (Equiv.trans f (finCongr (congrArg List.sum hks_eq)))
  refine ⟨fun i => by simp, f', ?_, ?_⟩
  · intro v₁ v₂ he; dsimp only [f'] at he; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] at he
    rw [cast_vert_next hks_eq.symm, cast_vert_next hks_eq.symm] at he; exact (Equiv.cast _).injective (hf_inj he)
  · intro j
    have hj_lt : j.1 < q := by simpa using j.2
    have hv : ∀ (p : ℕ) (hp : p < 2),
        (f' ⟨⟨(ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5).length + j.1, by simp; omega⟩,
             ⟨p, by rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left, List.getElem_replicate]; omega⟩⟩ : ℕ) = extV (s - q + j.1) p := by
      intro p hp; dsimp only [f']; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, hf_val]
      let w := (Equiv.cast (congrArg Vert hks_eq.symm)) ⟨⟨(ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5).length + j.1, by simp; omega⟩,
             ⟨p, by rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left, List.getElem_replicate]; omega⟩⟩
      have ⟨hc, hp'⟩ := cast_vert_coords hks_eq.symm ⟨⟨(ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5).length + j.1, by simp; omega⟩,
             ⟨p, by rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left, List.getElem_replicate]; omega⟩⟩
      change w.1.1 = _ at hc; change w.2.1 = p at hp'
      simp only [List.length_append, List.length_replicate] at hc
      change (if h1 : w.1.1 < ks_H.length then _ else if h2 : w.1.1 < ks_H.length + (p1 + (p2 - s)) then _
        else if w.2.1 = 2 then _ else if w.2.1 = 3 then _ else if w.2.1 = 4 then _ else extV (w.1.1 - (ks_H.length + (p1 + (p2 - s)))) w.2.1) = _
      rw [dif_neg (by omega), dif_neg (by omega), hp', if_neg (by omega), if_neg (by omega), if_neg (by omega), hc]
      congr 1; omega
    have hr_j : rOf (s - q + j.1) = j.1 := by dsimp only [rOf]; rw [if_neg (by omega)]; omega
    have ⟨hBo, hTo⟩ := hAct j.1 hj_lt
    constructor
    · rw [hv 0 (by decide)]; simp only [extV, hr_j, hBo, ↓reduceIte]; omega
    · rw [hv 1 (by decide), hsum_eq]; simp only [extV, hr_j, hTo, Nat.reduceEqDiff, ↓reduceIte]; omega

set_option maxHeartbeats 2400000 in
lemma RegCBase.stretch_k2 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (s q : ℕ) (hq_pos : 1 ≤ q) (hq_le : q ≤ s) (hs_le : s ≤ p2) (dual : Bool)
    (perm : Fin p2 ≃ Fin p2) (Bo To : ℕ → ℕ)
    (hBo_rng : ∀ i < s, 1 ≤ Bo i ∧ Bo i ≤ s + q) (hTo_rng : ∀ i < s, 1 ≤ To i ∧ To i ≤ s + q)
    (hBo_inj : ∀ i1 < s, ∀ i2 < s, Bo i1 = Bo i2 → i1 = i2)
    (hTo_inj : ∀ i1 < s, ∀ i2 < s, To i1 = To i2 → i1 = i2)
    (hBo_b2  : ∀ i < s, ∀ j < q, Bo i ≠ (if dual then s + q - 1 - j else s + q - j))
    (hTo_t2  : ∀ i < s, ∀ j < q, To i ≠ (if dual then s + q - j else s + q - 1 - j))
    (hbt_inj : ∀ i1 < s, ∀ i2 < s, Bo i1 + To i1 = Bo i2 + To i2 → i1 = i2)
    (hbt_b2t2 : ∀ i < s, ∀ j < q, Bo i + To i ≠ 2 * (s + q) - 1 - 2 * j)
    (htb_inj : ∀ j1 < q, ∀ j2 < q,
      To j1 + (if dual then s + q - 1 - j1 else s + q - j1) =
      To j2 + (if dual then s + q - 1 - j2 else s + q - j2) → j1 = j2)
    (hzb_inj : ∀ i1 (h1 : i1 < s), ∀ i2 (h2 : i2 < s),
      ((perm ⟨i1, by omega⟩).1 : ℤ) - (Bo i1 : ℤ) = ((perm ⟨i2, by omega⟩).1 : ℤ) - (Bo i2 : ℤ) → i1 = i2)
    (htx_inj : ∀ i1 (h1 : i1 < s), ∀ i2 (h2 : i2 < s),
      ((perm ⟨i1, by omega⟩).1 : ℤ) - ((if i1 < q then (if dual then s + q - i1 else s + q - 1 - i1) else To i1 : ℕ) : ℤ) =
      ((perm ⟨i2, by omega⟩).1 : ℤ) - ((if i2 < q then (if dual then s + q - i2 else s + q - 1 - i2) else To i2 : ℕ) : ℤ) → i1 = i2)
    (htb_zb : ∀ j < q, ∀ i (hi : i < s),
      -((To j + (if dual then s + q - 1 - j else s + q - j) : ℕ) : ℤ) ≠ ((perm ⟨i, by omega⟩).1 : ℤ) - (Bo i : ℤ))
    (htb_tx : ∀ j < q, ∀ i (hi : i < s),
      -((To j + (if dual then s + q - 1 - j else s + q - j) : ℕ) : ℤ) ≠
        (x0 : ℤ) + ((perm ⟨i, by omega⟩).1 : ℤ) - ((if i < q then (if dual then s + q - i else s + q - 1 - i) else To i : ℕ) : ℤ))
    (hzb_tx : ∀ i1 (h1 : i1 < s), ∀ i2 (h2 : i2 < s),
      ((perm ⟨i1, by omega⟩).1 : ℤ) - (Bo i1 : ℤ) ≠
        (x0 : ℤ) + ((perm ⟨i2, by omega⟩).1 : ℤ) - ((if i2 < q then (if dual then s + q - i2 else s + q - 1 - i2) else To i2 : ℕ) : ℤ))
    (hzb_hi : ∀ i (hi : i < s), ((perm ⟨i, by omega⟩).1 : ℤ) - (Bo i : ℤ) < ((p1 + p2 : ℕ) : ℤ))
    (htx_hi : ∀ i (hi : i < s),
      (x0 : ℤ) + ((perm ⟨i, by omega⟩).1 : ℤ) - ((if i < q then (if dual then s + q - i else s + q - 1 - i) else To i : ℕ) : ℤ) < ((p1 + p2 : ℕ) : ℤ))
    (hzb_u  : ∀ i (hi : i < s), ∀ u (_hu : s ≤ u) (hu2 : u < p2),
      ((perm ⟨i, by omega⟩).1 : ℤ) - (Bo i : ℤ) ≠ (x0 : ℤ) + 2 * ((perm ⟨u, hu2⟩).1 : ℤ))
    (htx_u  : ∀ i (hi : i < s), ∀ u (_hu : s ≤ u) (hu2 : u < p2),
      ((perm ⟨i, by omega⟩).1 : ℤ) - ((if i < q then (if dual then s + q - i else s + q - 1 - i) else To i : ℕ) : ℤ) ≠
        2 * ((perm ⟨u, hu2⟩).1 : ℤ)) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) (List.replicate q 7) := by
  let N0 := 3 * p1 + 3 * p2 + ks_H.sum; let K := s + q
  let perm' := (shiftSQ p2 s q hq_le hs_le).trans perm
  let orig : ℕ → ℕ := fun i => if i < s - q then q + i else i - (s - q)
  have horig_lt : ∀ i < s, orig i < s := fun i hi => by dsimp only [orig]; split_ifs <;> omega
  have horig_inj : ∀ i1 < s, ∀ i2 < s, orig i1 = orig i2 → i1 = i2 := fun i1 h1 i2 h2 he => by
    dsimp only [orig] at he; split_ifs at he <;> omega
  have hperm'_lt : ∀ i (hi : i < s), (perm' ⟨i, by omega⟩).1 = (perm ⟨orig i, by have := horig_lt i hi; omega⟩).1 := fun i hi => by
    have hsh : shiftSQ p2 s q hq_le hs_le ⟨i, by omega⟩ = ⟨orig i, by have := horig_lt i hi; omega⟩ := by
      ext; dsimp only [shiftSQ, Equiv.coe_fn_mk, orig]
      by_cases h1 : i < s - q
      · rw [dif_pos h1, if_pos h1]
      · rw [dif_neg h1, dif_pos hi, if_neg h1]
    simp only [perm', Equiv.trans_apply, hsh]
  have hperm'_ge : ∀ u (hu : s ≤ u) (hu2 : u < p2), (perm' ⟨u, hu2⟩).1 = (perm ⟨u, hu2⟩).1 := fun u hu hu2 => by
    dsimp only [perm', Equiv.trans_apply, shiftSQ, Equiv.coe_fn_mk]
    rw [dif_neg (by omega), dif_neg (by omega)]
  let os := List.replicate (s - q) 5 ++ List.replicate q 7
  have hos_len : os.length = s := by simp [os]; omega
  have hos_el : ∀ i (hi : i < os.length), os[i]'hi = if i < s - q then 5 else 7 := fun i hi => by
    dsimp only [os]; split_ifs with h
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  let b2 : ℕ → ℕ := fun j => if dual then K - 1 - j else K - j
  let t2 : ℕ → ℕ := fun j => if dual then K - j else K - 1 - j
  let extV : ℕ → ℕ → ℕ := fun i p =>
    if i < s - q then
      if p = 0 then K - Bo (orig i) else N0 + K - 1 + To (orig i)
    else
      let j := i - (s - q)
      if p = 0 then K - b2 j else if p = 1 then N0 + K - 1 + t2 j
      else if p = 5 then K - Bo j else N0 + K - 1 + To j
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge
  have ⟨f, hf_val, hf_inj⟩ := B.stretch_generic hG K s hs_le perm' os hos_len
    (fun i hi => by rw [hos_el i hi]; split_ifs <;> omega)
    (by simp [os, K, smul_eq_mul]; omega) extV
    (fun i hi p hp p2' p3' p4' => by
      rw [hos_el i (by omega)] at hp; have := hBo_rng _ (horig_lt i hi); have := hTo_rng _ (horig_lt i hi)
      by_cases fi : i < s - q
      · dsimp only [extV]; rw [if_pos fi]; split_ifs <;> dsimp only [N0, K] <;> omega
      · have hj : i - (s - q) < q := by omega
        have := hBo_rng _ (by omega : i - (s - q) < s); have := hTo_rng _ (by omega : i - (s - q) < s)
        dsimp only [extV, b2, t2]; rw [if_neg fi]; split_ifs <;> dsimp only [N0, K] <;> omega)
    (fun i1 h1 p1' hp1' a1 b1 c1 i2 h2 p2' hp2' a2 b2' c2 he => by
      clear B hG hH2 hperm'_lt hperm'_ge perm' perm hbt_inj hbt_b2t2 htb_inj hzb_inj htx_inj htb_zb htb_tx hzb_tx hzb_hi htx_hi hzb_u htx_u
      rw [hos_el i1 (by omega)] at hp1'; rw [hos_el i2 (by omega)] at hp2'
      have o1 := horig_lt i1 h1; have o2 := horig_lt i2 h2
      have := hBo_rng _ o1; have := hTo_rng _ o1; have := hBo_rng _ o2; have := hTo_rng _ o2
      dsimp only [extV] at he
      by_cases f1 : i1 < s - q <;> by_cases f2 : i2 < s - q
      · rw [if_pos f1] at he hp1'; rw [if_pos f2] at he hp2'; split_ifs at he <;> try (dsimp only [N0, K] at he; omega)
        · exact ⟨horig_inj i1 h1 i2 h2 (hBo_inj _ o1 _ o2 (by omega)), by omega⟩
        · exact ⟨horig_inj i1 h1 i2 h2 (hTo_inj _ o1 _ o2 (by omega)), by omega⟩
      · rw [if_pos f1] at he hp1'; rw [if_neg f2] at he hp2'
        have j2 : i2 - (s - q) < q := by omega
        have := hBo_rng _ (by omega : i2 - (s - q) < s); have := hTo_rng _ (by omega : i2 - (s - q) < s)
        have hb2 : 1 ≤ b2 (i2 - (s - q)) ∧ b2 (i2 - (s - q)) ≤ K := by dsimp only [b2, K]; split_ifs <;> omega
        have ht2 : 1 ≤ t2 (i2 - (s - q)) ∧ t2 (i2 - (s - q)) ≤ K := by dsimp only [t2, K]; split_ifs <;> omega
        have hp1c : p1' = 0 ∨ p1' = 1 := by omega
        have hp2c : p2' = 0 ∨ p2' = 1 ∨ p2' = 5 ∨ p2' = 6 := by omega
        rcases hp1c with rfl | rfl <;> rcases hp2c with rfl | rfl | rfl | rfl <;>
          simp only [Nat.reduceEqDiff, ↓reduceIte] at he
        · exact absurd (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hBo_b2 _ o1 _ j2)
        · dsimp only [N0, K] at he; omega
        · have hbe := hBo_inj (orig i1) o1 (i2 - (s - q)) (by omega) (by dsimp only [K] at he; omega)
          have : orig i1 = q + i1 := by simp [orig, f1]
          omega
        · dsimp only [N0, K] at he; omega
        · dsimp only [N0, K] at he; omega
        · exact absurd (by dsimp only [t2, N0, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hTo_t2 _ o1 _ j2)
        · dsimp only [N0, K] at he; omega
        · have hte := hTo_inj (orig i1) o1 (i2 - (s - q)) (by omega) (by dsimp only [N0, K] at he; omega)
          have : orig i1 = q + i1 := by simp [orig, f1]
          omega
      · rw [if_neg f1] at he hp1'; rw [if_pos f2] at he hp2'
        have j1 : i1 - (s - q) < q := by omega
        have := hBo_rng _ (by omega : i1 - (s - q) < s); have := hTo_rng _ (by omega : i1 - (s - q) < s)
        have hb1 : 1 ≤ b2 (i1 - (s - q)) ∧ b2 (i1 - (s - q)) ≤ K := by dsimp only [b2, K]; split_ifs <;> omega
        have ht1 : 1 ≤ t2 (i1 - (s - q)) ∧ t2 (i1 - (s - q)) ≤ K := by dsimp only [t2, K]; split_ifs <;> omega
        have hp1c : p1' = 0 ∨ p1' = 1 ∨ p1' = 5 ∨ p1' = 6 := by omega
        have hp2c : p2' = 0 ∨ p2' = 1 := by omega
        rcases hp1c with rfl | rfl | rfl | rfl <;> rcases hp2c with rfl | rfl <;>
          simp only [Nat.reduceEqDiff, ↓reduceIte] at he
        · exact absurd (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hBo_b2 _ o2 _ j1)
        · dsimp only [N0, K] at he; omega
        · dsimp only [N0, K] at he; omega
        · exact absurd (by dsimp only [t2, N0, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hTo_t2 _ o2 _ j1)
        · have hbe := hBo_inj (i1 - (s - q)) (by omega) (orig i2) o2 (by dsimp only [K] at he; omega)
          have : orig i2 = q + i2 := by simp [orig, f2]
          omega
        · dsimp only [N0, K] at he; omega
        · dsimp only [N0, K] at he; omega
        · have hte := hTo_inj (i1 - (s - q)) (by omega) (orig i2) o2 (by dsimp only [N0, K] at he; omega)
          have : orig i2 = q + i2 := by simp [orig, f2]
          omega
      · rw [if_neg f1] at he hp1'; rw [if_neg f2] at he hp2'
        have j1 : i1 - (s - q) < q := by omega
        have j2 : i2 - (s - q) < q := by omega
        have := hBo_rng _ (by omega : i1 - (s - q) < s); have := hTo_rng _ (by omega : i1 - (s - q) < s)
        have := hBo_rng _ (by omega : i2 - (s - q) < s); have := hTo_rng _ (by omega : i2 - (s - q) < s)
        have hb1 : 1 ≤ b2 (i1 - (s - q)) ∧ b2 (i1 - (s - q)) ≤ K := by dsimp only [b2, K]; split_ifs <;> omega
        have ht1 : 1 ≤ t2 (i1 - (s - q)) ∧ t2 (i1 - (s - q)) ≤ K := by dsimp only [t2, K]; split_ifs <;> omega
        have hb2 : 1 ≤ b2 (i2 - (s - q)) ∧ b2 (i2 - (s - q)) ≤ K := by dsimp only [b2, K]; split_ifs <;> omega
        have ht2 : 1 ≤ t2 (i2 - (s - q)) ∧ t2 (i2 - (s - q)) ≤ K := by dsimp only [t2, K]; split_ifs <;> omega
        have hp1c : p1' = 0 ∨ p1' = 1 ∨ p1' = 5 ∨ p1' = 6 := by omega
        have hp2c : p2' = 0 ∨ p2' = 1 ∨ p2' = 5 ∨ p2' = 6 := by omega
        rcases hp1c with rfl | rfl | rfl | rfl <;> rcases hp2c with rfl | rfl | rfl | rfl <;>
          simp only [Nat.reduceEqDiff, ↓reduceIte] at he
        · exact ⟨by dsimp only [b2, K] at he; split_ifs at he <;> omega, rfl⟩
        · dsimp only [N0, K] at he; omega
        · exact absurd (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hBo_b2 (i2 - (s - q)) (by omega) _ j1)
        · dsimp only [N0, K] at he; omega
        · dsimp only [N0, K] at he; omega
        · exact ⟨by dsimp only [t2, N0, K] at he; split_ifs at he <;> omega, rfl⟩
        · dsimp only [N0, K] at he; omega
        · exact absurd (by dsimp only [t2, N0, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hTo_t2 (i2 - (s - q)) (by omega) _ j1)
        · exact absurd (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hBo_b2 (i1 - (s - q)) (by omega) _ j2)
        · dsimp only [N0, K] at he; omega
        · exact ⟨by have := hBo_inj (i1 - (s - q)) (by omega) (i2 - (s - q)) (by omega) (by dsimp only [K] at he; omega); omega, rfl⟩
        · dsimp only [N0, K] at he; omega
        · dsimp only [N0, K] at he; omega
        · exact absurd (by dsimp only [t2, N0, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hTo_t2 (i1 - (s - q)) (by omega) _ j2)
        · dsimp only [N0, K] at he; omega
        · exact ⟨by have := hTo_inj (i1 - (s - q)) (by omega) (i2 - (s - q)) (by omega) (by dsimp only [N0, K] at he; omega); omega, rfl⟩)
    (by
      have hfam : ∀ i (hi : i < s) p, p < os[i]'(by omega) → p ≠ 2 → p ≠ 3 →
          let valAt := fun p' => if p' = 2 then K + B.x2 (perm' ⟨i, by omega⟩).1
            else if p' = 3 then K + B.y2 (perm' ⟨i, by omega⟩).1
            else if p' = 4 then K + B.z2 (perm' ⟨i, by omega⟩).1 else extV i p'
          let d := (valAt ((p + 1) % os[i]'(by omega)) : ℤ) - (valAt p : ℤ)
          let oi := orig i; have hoi : oi < s := horig_lt i hi
          let rv := (perm ⟨oi, by omega⟩).1
          (¬ i < s - q ∧ p = 0 ∧ d = ((N0 - 1 : ℕ) : ℤ) + (2 * K - 1 - 2 * (i - (s - q)) : ℕ)) ∨
          (((i < s - q ∧ p = 0) ∨ (¬ i < s - q ∧ p = 5)) ∧ d = ((N0 - 1 : ℕ) : ℤ) + (Bo oi : ℤ) + (To oi : ℤ)) ∨
          (¬ i < s - q ∧ p = 6 ∧ d = -((N0 - 1 : ℕ) : ℤ) - ((To (i - (s - q)) + b2 (i - (s - q)) : ℕ) : ℤ)) ∨
          (p = 4 ∧ d = -((N0 - 1 : ℕ) : ℤ) + (rv : ℤ) - (Bo oi : ℤ)) ∨
          (p = 1 ∧ d = -((N0 - 1 : ℕ) : ℤ) + (x0 : ℤ) + (rv : ℤ) - ((if oi < q then t2 oi else To oi : ℕ) : ℤ)) := by
        intro i hi p hp p2' p3'; rw [hos_el i (by omega)] at hp ⊢
        have hoi := horig_lt i hi; have hpm := hperm'_lt i hi
        have hr_lt := (perm ⟨orig i, by omega⟩).2
        have hx := B.hx2_eq _ hr_lt; have hz := B.hz2_eq _ hr_lt
        have := hBo_rng _ hoi; have := hTo_rng _ hoi
        by_cases fi : i < s - q
        · rw [if_pos fi] at hp ⊢
          have hoi_ge : ¬ orig i < q := by dsimp only [orig]; rw [if_pos fi]; omega
          have hp_c : p = 0 ∨ p = 1 ∨ p = 4 := by omega
          rcases hp_c with rfl | rfl | rfl
          · right; left; refine ⟨Or.inl ⟨fi, rfl⟩, ?_⟩
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, extV, if_pos fi]; dsimp only [N0, K]; omega
          · right; right; right; right; refine ⟨rfl, ?_⟩
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, extV, if_pos fi, hpm, hx, if_neg hoi_ge]; dsimp only [N0, K]; omega
          · right; right; right; left; refine ⟨rfl, ?_⟩
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, extV, if_pos fi, hpm, hz]; dsimp only [N0, K]; omega
        · rw [if_neg fi] at hp ⊢
          have hoi_eq : orig i = i - (s - q) := by dsimp only [orig]; rw [if_neg fi]
          have hoi_lt : orig i < q := by omega
          have := hBo_rng _ (by omega : i - (s - q) < s); have := hTo_rng _ (by omega : i - (s - q) < s)
          have hp_c : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
          rcases hp_c with rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨fi, rfl, ?_⟩
            dsimp only [extV]; rw [if_neg fi, if_neg fi]
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; dsimp only [b2, t2, N0, K]; split_ifs <;> omega
          · right; right; right; right; refine ⟨rfl, ?_⟩
            dsimp only [extV]; rw [if_neg fi]
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, hpm]
            rw [hx, if_pos hoi_lt, congrArg t2 hoi_eq]; dsimp only [t2, N0, K]; split_ifs <;> omega
          · right; right; right; left; refine ⟨rfl, ?_⟩
            dsimp only [extV]; rw [if_neg fi]
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, hpm]
            rw [hz, congrArg Bo hoi_eq]; dsimp only [N0, K]; omega
          · right; left; refine ⟨Or.inr ⟨fi, rfl⟩, ?_⟩
            dsimp only [extV]; rw [if_neg fi, if_neg fi]
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, hoi_eq]; dsimp only [N0, K]; omega
          · right; right; left; refine ⟨fi, rfl, ?_⟩
            dsimp only [extV]; rw [if_neg fi, if_neg fi]
            simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; dsimp only [b2, N0, K]; split_ifs <;> omega
      constructor
      · intro i1 h1 p1' hp1' a1 b1 i2 h2 p2' hp2' a2 b2' he
        have o1 := horig_lt i1 h1; have o2 := horig_lt i2 h2
        have := hBo_rng _ o1; have := hTo_rng _ o1; have := hBo_rng _ o2; have := hTo_rng _ o2
        have hb1 := hzb_hi _ o1; have hb2 := hzb_hi _ o2; have ht1 := htx_hi _ o1; have ht2 := htx_hi _ o2
        rcases hfam i1 h1 p1' hp1' a1 b1 with ⟨f1, q1, d1⟩ | ⟨q1, d1⟩ | ⟨f1, q1, d1⟩ | ⟨q1, d1⟩ | ⟨q1, d1⟩ <;>
        rcases hfam i2 h2 p2' hp2' a2 b2' with ⟨f2, q2, d2⟩ | ⟨q2, d2⟩ | ⟨f2, q2, d2⟩ | ⟨q2, d2⟩ | ⟨q2, d2⟩
        all_goals (dsimp only [] at he; rw [d1, d2] at he; clear d1 d2 hfam B hG hH2 hos_el extV hperm'_lt hperm'_ge perm' hBo_inj hTo_inj hBo_b2 hTo_t2 hzb_u htx_u)
        · exact ⟨by dsimp only [K] at he; omega, by omega⟩
        · exact absurd (by dsimp only [K] at he; omega) (hbt_b2t2 _ o2 (i1 - (s - q)) (by omega))
        · dsimp only [b2, N0, K] at he; split_ifs at he <;> omega
        · dsimp only [N0, K] at he; omega
        · dsimp only [t2, N0, K] at he ht2; split_ifs at he ht2 <;> omega
        · exact absurd (by dsimp only [K] at he; omega) (hbt_b2t2 _ o1 (i2 - (s - q)) (by omega))
        · have := horig_inj i1 h1 i2 h2 (hbt_inj _ o1 _ o2 (by omega))
          exact ⟨this, by rcases q1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases q2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
        · dsimp only [b2, N0, K] at he; split_ifs at he <;> omega
        · dsimp only [N0, K] at he; omega
        · dsimp only [t2, N0, K] at he ht2; split_ifs at he ht2 <;> omega
        · dsimp only [b2, N0, K] at he; split_ifs at he <;> omega
        · dsimp only [b2, N0, K] at he; split_ifs at he <;> omega
        · have := htb_inj (i1 - (s - q)) (by omega) (i2 - (s - q)) (by omega) (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega)
          exact ⟨by omega, by omega⟩
        · exact absurd (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (htb_zb (i1 - (s - q)) (by omega) _ o2)
        · exact absurd (by dsimp only [b2, t2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (htb_tx (i1 - (s - q)) (by omega) _ o2)
        · dsimp only [N0, K] at he; omega
        · dsimp only [N0, K] at he; omega
        · exact absurd (by dsimp only [b2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (htb_zb (i2 - (s - q)) (by omega) _ o1)
        · exact ⟨horig_inj i1 h1 i2 h2 (hzb_inj _ o1 _ o2 (by omega)), by omega⟩
        · exact absurd (by dsimp only [t2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hzb_tx _ o1 _ o2)
        · dsimp only [t2, N0, K] at he ht1; split_ifs at he ht1 <;> omega
        · dsimp only [t2, N0, K] at he ht1; split_ifs at he ht1 <;> omega
        · exact absurd (by dsimp only [b2, t2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (htb_tx (i2 - (s - q)) (by omega) _ o1)
        · exact absurd (by dsimp only [t2, K] at he ⊢; split_ifs at he ⊢ <;> omega) (hzb_tx _ o2 _ o1)
        · exact ⟨horig_inj i1 h1 i2 h2 (htx_inj _ o1 _ o2 (by dsimp only [t2, K] at he ⊢; split_ifs at he ⊢ <;> omega)), by omega⟩
      · intro i hi p hp p2' p3'; have oi := horig_lt i hi
        have := hBo_rng _ oi; have := hTo_rng _ oi; have hb := hzb_hi _ oi; have ht := htx_hi _ oi
        rcases hfam i hi p hp p2' p3' with ⟨fi, _, hd⟩ | ⟨_, hd⟩ | ⟨fi, _, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩
        · dsimp only []; rw [hd]; refine ⟨Or.inl (by dsimp only [K] at *; omega), fun u hu hu2 => ?_⟩
          have hxu := B.hx2_lt _ (perm ⟨u, hu2⟩).2; rw [B.hx2_eq _ (perm ⟨u, hu2⟩).2] at hxu
          rw [hperm'_ge u hu hu2, B.hx2_eq _ (perm ⟨u, hu2⟩).2, B.hz2_eq _ (perm ⟨u, hu2⟩).2]; dsimp only [N0, K] at *; omega
        · dsimp only []; rw [hd]; refine ⟨Or.inl (by omega), fun u hu hu2 => ?_⟩
          have hxu := B.hx2_lt _ (perm ⟨u, hu2⟩).2; rw [B.hx2_eq _ (perm ⟨u, hu2⟩).2] at hxu
          rw [hperm'_ge u hu hu2, B.hx2_eq _ (perm ⟨u, hu2⟩).2, B.hz2_eq _ (perm ⟨u, hu2⟩).2]; dsimp only [N0] at *; omega
        · dsimp only []; rw [hd]; refine ⟨Or.inr (by dsimp only [b2, K] at *; split_ifs <;> omega), fun u hu hu2 => ?_⟩
          rw [hperm'_ge u hu hu2, B.hx2_eq _ (perm ⟨u, hu2⟩).2, B.hz2_eq _ (perm ⟨u, hu2⟩).2]; dsimp only [b2, N0, K] at *; split_ifs <;> omega
        · dsimp only []; rw [hd]; refine ⟨Or.inr (by omega), fun u hu hu2 => ?_⟩
          rw [hperm'_ge u hu hu2, B.hx2_eq _ (perm ⟨u, hu2⟩).2, B.hz2_eq _ (perm ⟨u, hu2⟩).2]
          have hzu := hzb_u _ oi u hu hu2; dsimp only [N0] at *; omega
        · dsimp only []; rw [hd]; refine ⟨Or.inr (by dsimp only [t2, K] at *; split_ifs at ht ⊢ <;> omega), fun u hu hu2 => ?_⟩
          rw [hperm'_ge u hu hu2, B.hx2_eq _ (perm ⟨u, hu2⟩).2, B.hz2_eq _ (perm ⟨u, hu2⟩).2]
          have htu := htx_u _ oi u hu hu2; dsimp only [t2, N0, K] at *; split_ifs at htu ⊢ <;> omega)
  have hks_eq : ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ os =
      (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) ++ List.replicate q 7 := by
    simp [os]
  have hsum_eq : ((ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) ++ List.replicate q 7).sum =
      N0 + 2 * K := by simp [N0, K, smul_eq_mul]; omega
  let f' := Equiv.trans (Equiv.cast (congrArg Vert hks_eq.symm))
    (Equiv.trans f (finCongr (congrArg List.sum hks_eq)))
  have hf'_inj : Function.Injective (fun v => ((f' (next v) : ℕ) : ℤ) - (f' v : ℕ)) := by
    intro v₁ v₂ he; dsimp only [f'] at he; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] at he
    rw [cast_vert_next hks_eq.symm, cast_vert_next hks_eq.symm] at he; exact (Equiv.cast _).injective (hf_inj he)
  have hf'_act : ∀ (j : Fin (List.replicate q 7).length) (p : ℕ) (hp : p < 2),
      (f' ⟨⟨(ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5).length + j.1, by have := j.2; simp at this ⊢; omega⟩,
           ⟨p, by rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left, List.getElem_replicate]; omega⟩⟩ : ℕ) = extV (s - q + j.1) p := by
    intro j p hp; dsimp only [f']; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, hf_val]
    let w := (Equiv.cast (congrArg Vert hks_eq.symm)) ⟨⟨(ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5).length + j.1, by have := j.2; simp at this ⊢; omega⟩,
           ⟨p, by rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left, List.getElem_replicate]; omega⟩⟩
    have ⟨hc, hp'⟩ := cast_vert_coords hks_eq.symm ⟨⟨(ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5).length + j.1, by have := j.2; simp at this ⊢; omega⟩,
           ⟨p, by rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left, List.getElem_replicate]; omega⟩⟩
    change w.1.1 = _ at hc; change w.2.1 = p at hp'
    simp only [List.length_append, List.length_replicate] at hc
    change (if h1 : w.1.1 < ks_H.length then _ else if h2 : w.1.1 < ks_H.length + (p1 + (p2 - s)) then _
      else if w.2.1 = 2 then _ else if w.2.1 = 3 then _ else if w.2.1 = 4 then _ else extV (w.1.1 - (ks_H.length + (p1 + (p2 - s)))) w.2.1) = _
    rw [dif_neg (by omega), dif_neg (by omega), hp', if_neg (by omega), if_neg (by omega), if_neg (by omega), hc]
    congr 1; omega
  cases hdual : dual
  · refine ⟨fun i => by simp, f', hf'_inj, fun j => ?_⟩
    have hj : j.1 < q := by simpa using j.2
    constructor
    · rw [hf'_act j 0 (by decide)]; simp only [extV, b2, hdual, K]; rw [if_neg (by omega)]; simp; omega
    · rw [hf'_act j 1 (by decide), hsum_eq]; simp only [extV, t2, hdual, K]; rw [if_neg (by omega)]; simp; omega
  · refine hasStateU_of_dual (fun L hL => by
      simp only [List.mem_append, List.mem_replicate] at hL
      rcases hL with (hL | ⟨_, rfl⟩) | ⟨_, rfl⟩; exact hH2 L hL; decide; decide)
      ⟨fun i => by simp, f', hf'_inj, fun j => ?_⟩
    have hj : j.1 < q := by simpa using j.2
    constructor
    · rw [hf'_act j 0 (by decide)]; simp only [extV, b2, hdual, K]; rw [if_neg (by omega)]; simp; omega
    · rw [hf'_act j 1 (by decide), hsum_eq]; simp only [extV, t2, hdual, K]; rw [if_neg (by omega)]; simp; omega

lemma RegCBase.stretch_s1_l7 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hx0_hi : x0 + 1 ≤ p1 + p2) :
    HasCycleGDL (ks_H ++ List.replicate (p1 + (p2 - 1)) 3 ++ [7]) := by
  let N0 := 3 * p1 + 3 * p2 + ks_H.sum; have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge
  let extV : ℕ → ℕ → ℕ := fun _ p => match p with | 0 => 0 | 1 => N0 + 3 | 5 => 1 | _ => N0 + 2
  have ⟨f, _, hinj⟩ := B.stretch_generic hG 2 1 (by omega) (Equiv.refl _) [7] rfl
    (fun i hi => by cases i; simp; simp at hi) (by simp) extV
    (fun _ hi p hp a b c => by simp at hp; match p with | 0 | 1 | 5 | 6 => simp only [extV, N0]; try omega | 2 | 3 | 4 => omega | n + 7 => omega)
    (fun i1 h1 p1' hp1' a1 b1 c1 i2 h2 p2' hp2' a2 b2 c2 he => by
      simp at hp1' hp2'; have : i1 = 0 ∧ i2 = 0 := ⟨by omega, by omega⟩; rcases this with ⟨rfl, rfl⟩
      match p1', p2' with
      | 0, 0 | 1, 1 | 5, 5 | 6, 6 => exact ⟨rfl, rfl⟩
      | 0, 1 | 0, 5 | 0, 6 | 1, 0 | 1, 5 | 1, 6 | 5, 0 | 5, 1 | 5, 6 | 6, 0 | 6, 1 | 6, 5 => simp only [extV, N0] at he; omega
      | 2, _ | 3, _ | 4, _ | _, 2 | _, 3 | _, 4 => omega | n + 7, _ | _, n + 7 => omega)
    (by
      have hx := B.hx2_eq 0 (by omega); have hz := B.hz2_eq 0 (by omega)
      have hd : ∀ p < 7, p ≠ 2 → p ≠ 3 →
          ((if (p + 1) % 7 = 2 then 2 + B.x2 0 else if (p + 1) % 7 = 3 then 2 + B.y2 0 else if (p + 1) % 7 = 4 then 2 + B.z2 0 else extV 0 ((p + 1) % 7) : ℕ) : ℤ) -
          ((if p = 2 then 2 + B.x2 0 else if p = 3 then 2 + B.y2 0 else if p = 4 then 2 + B.z2 0 else extV 0 p : ℕ) : ℤ) =
          if p = 0 then (N0 : ℤ) + 3 else if p = 1 then (x0 : ℤ) - (N0 : ℤ) - 1 else if p = 4 then -(N0 : ℤ) else if p = 5 then (N0 : ℤ) + 1 else -(N0 : ℤ) - 2 := by
        intro p hp a b
        match p with | 0 | 1 | 4 | 5 | 6 => simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, extV, hx, hz]; dsimp only [N0]; omega | 2 | 3 => omega | n + 7 => omega
      constructor
      · intro i1 h1 p1' hp1' a1 b1 i2 h2 p2' hp2' a2 b2 he
        have : i1 = 0 ∧ i2 = 0 := ⟨by omega, by omega⟩; rcases this with ⟨rfl, rfl⟩
        simp only [List.getElem_cons_zero, Equiv.refl_apply] at he hp1' hp2'
        rw [hd p1' hp1' a1 b1, hd p2' hp2' a2 b2] at he
        match p1', p2' with
        | 0, 0 | 1, 1 | 4, 4 | 5, 5 | 6, 6 => exact ⟨rfl, rfl⟩
        | 0, 1 | 0, 4 | 0, 5 | 0, 6 | 1, 0 | 1, 4 | 1, 5 | 1, 6 | 4, 0 | 4, 1 | 4, 5 | 4, 6
        | 5, 0 | 5, 1 | 5, 4 | 5, 6 | 6, 0 | 6, 1 | 6, 4 | 6, 5 => simp only [Nat.reduceEqDiff, ↓reduceIte, N0] at he; omega
        | 2, _ | 3, _ | _, 2 | _, 3 => omega | n + 7, _ | _, n + 7 => omega
      · intro i hi p hp a b; have hi0 : i = 0 := by omega
        subst hi0; simp only [List.getElem_cons_zero, Equiv.refl_apply] at hp ⊢
        rw [hd p hp a b]
        refine ⟨by match p with | 0 | 1 | 4 | 5 | 6 => simp only [Nat.reduceEqDiff, ↓reduceIte, N0]; omega | 2 | 3 => omega | n + 7 => omega, fun u hu hu2 => ?_⟩
        rw [B.hx2_eq u hu2, B.hz2_eq u hu2]
        match p with | 0 | 1 | 4 | 5 | 6 => simp only [Nat.reduceEqDiff, ↓reduceIte, N0]; omega | 2 | 3 => omega | n + 7 => omega)
  exact ⟨f, hinj⟩

lemma RegCBase.stretch_s1_l9 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hx0_hi : x0 + 1 ≤ p1 + p2) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - 1)) 3) [9] := by
  let N0 := 3 * p1 + 3 * p2 + ks_H.sum; have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge
  let extV : ℕ → ℕ → ℕ := fun _ p => match p with | 0 => 0 | 1 => N0 + 4 | 5 => 2 | 6 => N0 + 5 | 7 => 1 | _ => N0 + 3
  have ⟨f, hf_val, hinj⟩ := B.stretch_generic hG 3 1 (by omega) (Equiv.refl _) [9] rfl
    (fun i hi => by cases i; simp; simp at hi) (by simp) extV
    (fun _ hi p hp a b c => by simp at hp; match p with | 0 | 1 | 5 | 6 | 7 | 8 => simp only [extV, N0]; try omega | 2 | 3 | 4 => omega | n + 9 => omega)
    (fun i1 h1 p1' hp1' a1 b1 c1 i2 h2 p2' hp2' a2 b2 c2 he => by
      simp at hp1' hp2'; have : i1 = 0 ∧ i2 = 0 := ⟨by omega, by omega⟩; rcases this with ⟨rfl, rfl⟩
      match p1', p2' with
      | 0, 0 | 1, 1 | 5, 5 | 6, 6 | 7, 7 | 8, 8 => exact ⟨rfl, rfl⟩
      | 0, 1 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 1, 0 | 1, 5 | 1, 6 | 1, 7 | 1, 8
      | 5, 0 | 5, 1 | 5, 6 | 5, 7 | 5, 8 | 6, 0 | 6, 1 | 6, 5 | 6, 7 | 6, 8
      | 7, 0 | 7, 1 | 7, 5 | 7, 6 | 7, 8 | 8, 0 | 8, 1 | 8, 5 | 8, 6 | 8, 7 => simp only [extV, N0] at he; omega
      | 2, _ | 3, _ | 4, _ | _, 2 | _, 3 | _, 4 => omega | n + 9, _ | _, n + 9 => omega)
    (by
      have hx := B.hx2_eq 0 (by omega); have hz := B.hz2_eq 0 (by omega)
      have hd : ∀ p < 9, p ≠ 2 → p ≠ 3 →
          ((if (p + 1) % 9 = 2 then 3 + B.x2 0 else if (p + 1) % 9 = 3 then 3 + B.y2 0 else if (p + 1) % 9 = 4 then 3 + B.z2 0 else extV 0 ((p + 1) % 9) : ℕ) : ℤ) -
          ((if p = 2 then 3 + B.x2 0 else if p = 3 then 3 + B.y2 0 else if p = 4 then 3 + B.z2 0 else extV 0 p : ℕ) : ℤ) =
          if p = 0 then (N0 : ℤ) + 4 else if p = 1 then (x0 : ℤ) - (N0 : ℤ) - 1 else if p = 4 then -(N0 : ℤ) else if p = 5 then (N0 : ℤ) + 3 else if p = 6 then -(N0 : ℤ) - 4 else if p = 7 then (N0 : ℤ) + 2 else -(N0 : ℤ) - 3 := by
        intro p hp a b
        match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8 => simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, extV, hx, hz]; dsimp only [N0]; omega | 2 | 3 => omega | n + 9 => omega
      constructor
      · intro i1 h1 p1' hp1' a1 b1 i2 h2 p2' hp2' a2 b2 he
        have : i1 = 0 ∧ i2 = 0 := ⟨by omega, by omega⟩; rcases this with ⟨rfl, rfl⟩
        simp only [List.getElem_cons_zero, Equiv.refl_apply] at he hp1' hp2'
        rw [hd p1' hp1' a1 b1, hd p2' hp2' a2 b2] at he
        match p1', p2' with
        | 0, 0 | 1, 1 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 => exact ⟨rfl, rfl⟩
        | 0, 1 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 1, 0 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8
        | 4, 0 | 4, 1 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 5, 0 | 5, 1 | 5, 4 | 5, 6 | 5, 7 | 5, 8
        | 6, 0 | 6, 1 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 7, 0 | 7, 1 | 7, 4 | 7, 5 | 7, 6 | 7, 8
        | 8, 0 | 8, 1 | 8, 4 | 8, 5 | 8, 6 | 8, 7 => simp only [Nat.reduceEqDiff, ↓reduceIte, N0] at he; omega
        | 2, _ | 3, _ | _, 2 | _, 3 => omega | n + 9, _ | _, n + 9 => omega
      · intro i hi p hp a b; have hi0 : i = 0 := by omega
        subst hi0; simp only [List.getElem_cons_zero, Equiv.refl_apply] at hp ⊢
        rw [hd p hp a b]
        refine ⟨by match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8 => simp only [Nat.reduceEqDiff, ↓reduceIte, N0]; omega | 2 | 3 => omega | n + 9 => omega, fun u hu hu2 => ?_⟩
        rw [B.hx2_eq u hu2, B.hz2_eq u hu2]
        match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8 => simp only [Nat.reduceEqDiff, ↓reduceIte, N0]; omega | 2 | 3 => omega | n + 9 => omega)
  have hsum : (ks_H ++ List.replicate (p1 + (p2 - 1)) 3 ++ [9]).sum = N0 + 6 := by
    simp [N0, smul_eq_mul]; omega
  refine ⟨fun i => by rcases i with ⟨v, hv⟩; simp at hv; subst hv; simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega, f, hinj, fun i => ?_⟩
  rcases i with ⟨v, hv⟩; simp at hv; subst hv
  constructor
  · rw [hf_val]; simp [extV]
  · rw [hf_val, hsum]; simp [extV]

-- ============================================================================
-- THE 6 CLOSED-FORM EVEN-x0 STRETCH FORMULAS (ZERO SEARCH, PURE `omega`!)
-- ============================================================================

/-- Formula 1: `K = s` (`q = 0`, `f5 ≥ 2`, OR `f5 = 1 ∧ s % 2 = 1`) → `State U(q)` at `C_5`! -/
lemma RegCBase.formula_k1 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H)
    (s q : ℕ) (hs_pos : 1 ≤ s) (hq_le : q ≤ s) (hs1 : s ≤ p1 - 2) (hs2 : x0 + s ≤ p1 + p2)
    (hcond : q = 0 ∨ q + 2 ≤ s ∨ (q + 1 = s ∧ s % 2 = 1)) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5) (List.replicate q 5) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge; have hx0e := B.hx0_even
  let Bo : ℕ → ℕ := fun r => s - r
  let To : ℕ → ℕ := fun r =>
    if s = 1 then 1
    else if s = 2 then 2 - r
    else if s % 2 = 1 then (if r + 1 < s then s - 1 - r else s)
    else (if r + 2 < s then s - 1 - r else if r + 2 = s then s else 1)
  refine B.stretch_k1 hG s q hq_le (by omega) Bo To ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals clear B hG ks_H L_H
  · intro r hr; dsimp only [Bo]; omega
  · intro r hr; dsimp only [To]; split_ifs <;> omega
  · intro r1 h1 r2 h2 he; dsimp only [Bo] at he; omega
  · intro r1 h1 r2 h2 he; dsimp only [To] at he; split_ifs at he <;> omega
  · intro r hr; dsimp only [Bo, To]; split_ifs <;> omega
  · intro r1 h1 r2 h2 he; dsimp only [Bo, To] at he; split_ifs at he <;> omega
  · intro r1 h1 r2 h2 he; dsimp only [Bo] at he; omega
  · intro r1 h1 r2 h2 he; dsimp only [To] at he; split_ifs at he <;> omega
  · intro r1 h1 r2 h2 he; dsimp only [Bo, To] at he; split_ifs at he <;> omega
  · intro r hr; dsimp only [To]; split_ifs <;> omega
  · intro r hr; dsimp only [To]; split_ifs <;> omega

/-- Formula 2: `s = 2, q = 1` (`K = 3`, `perm = swap 1 2`, `r = 0 → C_7` in `State U(1)`, `r = 2 → C_5`). -/
lemma RegCBase.formula_s2_q1 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (hs2 : x0 + 2 ≤ p1 + p2) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - 2)) 3 ++ List.replicate 1 5) (List.replicate 1 7) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge; have hx0e := B.hx0_even
  let perm : Fin p2 ≃ Fin p2 := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hp0 : (perm ⟨0, by omega⟩).1 = 0 := by simp [perm, Equiv.swap_apply_of_ne_of_ne]
  have hp1' : (perm ⟨1, by omega⟩).1 = 2 := by simp [perm]
  have hpu : ∀ u (hu : 2 ≤ u) (hu2 : u < p2), 1 ≤ (perm ⟨u, hu2⟩).1 := by
    intro u hu hu2; by_cases h2 : u = 2
    · subst h2; simp [perm]
    · have hne1 : (⟨u, hu2⟩ : Fin p2) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hne2 : (⟨u, hu2⟩ : Fin p2) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have : perm ⟨u, hu2⟩ = ⟨u, hu2⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
      rw [this]; dsimp only; omega
  let Bo : ℕ → ℕ := fun i => if i = 0 then 2 else 1
  let To : ℕ → ℕ := fun i => if i = 0 then 1 else 3
  refine B.stretch_k2 hG hH2 2 1 (by omega) (by omega) (by omega) false perm Bo To ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro i1 h1 i2 h2 he; match i1, i2 with | 0, 0 | 1, 1 => rfl | 0, 1 | 1, 0 => simp [Bo] at he | n + 2, _ | _, n + 2 => omega
  · intro i1 h1 i2 h2 he; match i1, i2 with | 0, 0 | 1, 1 => rfl | 0, 1 | 1, 0 => simp [To] at he | n + 2, _ | _, n + 2 => omega
  · intro i hi j hj; match i, j with | 0, 0 | 1, 0 => decide | n + 2, _ | _, n + 1 => omega
  · intro i hi j hj; match i, j with | 0, 0 | 1, 0 => decide | n + 2, _ | _, n + 1 => omega
  · intro i1 h1 i2 h2 he; match i1, i2 with | 0, 0 | 1, 1 => rfl | 0, 1 | 1, 0 => simp [Bo, To] at he | n + 2, _ | _, n + 2 => omega
  · intro i hi j hj; match i, j with | 0, 0 | 1, 0 => decide | n + 2, _ | _, n + 1 => omega
  · intro j1 h1 j2 h2 _; omega
  · intro i1 h1 i2 h2 he; match i1, i2 with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => simp [hp0, hp1', Bo] at he
    | n + 2, _ | _, n + 2 => omega
  · intro i1 h1 i2 h2 he; match i1, i2 with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => simp [hp0, hp1', To] at he
    | n + 2, _ | _, n + 2 => omega
  · intro j hj i hi; match j, i with
    | 0, 0 | 0, 1 => simp [hp0, hp1', Bo, To]
    | n + 1, _ | _, n + 2 => omega
  · intro j hj i hi; match j, i with
    | 0, 0 | 0, 1 => simp [hp0, hp1', To]; try omega
    | n + 1, _ | _, n + 2 => omega
  · intro i1 h1 i2 h2; match i1, i2 with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [hp0, hp1', Bo, To]; omega
    | n + 2, _ | _, n + 2 => omega
  · intro i hi; match i with | 0 | 1 => simp [hp0, hp1', Bo]; omega | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => simp [hp0, hp1', To]; omega | n + 2 => omega
  · intro i hi u hu hu2; have := hpu u hu hu2; match i with | 0 | 1 => simp [hp0, hp1', Bo]; omega | n + 2 => omega
  · intro i hi u hu hu2; have := hpu u hu hu2; match i with | 0 | 1 => simp [hp0, hp1', To]; omega | n + 2 => omega

/-- Formula 3: `f5 = 0, q = s ≥ 2` EVEN (`K = 2*s`, `State U(s)` at `C_7`). -/
lemma RegCBase.formula_f5_0_even {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (s : ℕ) (hs2 : 2 ≤ s) (hsev : s % 2 = 0) (_hs_p1 : s ≤ p1 - 2) (hs_p2 : x0 + s ≤ p1 + p2) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate 0 5) (List.replicate s 7) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge; have hx0e := B.hx0_even
  let Bo : ℕ → ℕ := fun i => s - i
  let To : ℕ → ℕ := fun i => if i = 0 then 2 * s else s - i
  rw [← Nat.sub_self s]
  refine B.stretch_k2 hG hH2 s s (by omega) (le_refl s) (by omega) false (Equiv.refl _) Bo To
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals clear B hG hH2 ks_H L_H
  · intro i hi; dsimp only [Bo]; omega
  · intro i hi; dsimp only [To]; split_ifs <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo] at he; omega
  · intro i1 h1 i2 h2 he; dsimp only [To] at he; split_ifs at he <;> omega
  · intro i hi j hj; dsimp only [Bo]; simp; omega
  · intro i hi j hj; dsimp only [To]; simp; split_ifs <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo, To] at he; split_ifs at he <;> omega
  · intro i hi j hj; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro j1 h1 j2 h2 he; dsimp only [To] at he; simp at he; split_ifs at he <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo] at he; simp at he; omega
  · intro i1 h1 i2 h2 he; simp [h1, h2] at he; omega
  · intro j hj i hi; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro j hj i hi; dsimp only [To]; simp [hi]; split_ifs <;> omega
  · intro i1 h1 i2 h2; dsimp only [Bo]; simp [h2]; omega
  · intro i hi; dsimp only [Bo]; simp; omega
  · intro i hi; simp [hi]; omega
  · intro i hi u hu hu2; dsimp only [Bo]; simp; omega
  · intro i hi u hu hu2; simp [hi]; omega

/-- Formula 4: `f5 = 0, q = s ≥ 3` ODD (`K = 2*s`, `Dual U'(s)` → `State U(s)` at `C_7`). -/
lemma RegCBase.formula_f5_0_odd {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (s : ℕ) (hs3 : 3 ≤ s) (hsod : s % 2 = 1) (hs_p1 : s ≤ p1 - 2) (hs_p2 : x0 + s ≤ p1 + p2) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate 0 5) (List.replicate s 7) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge; have hx0e := B.hx0_even
  -- `Bo = [s - 1, 2*s, s - 2, ..., 1]`, `To = [s, s - 1, ..., 1]`!
  let Bo : ℕ → ℕ := fun i => if i = 0 then s - 1 else if i = 1 then 2 * s else s - i
  let To : ℕ → ℕ := fun i => s - i
  rw [← Nat.sub_self s]
  refine B.stretch_k2 hG hH2 s s (by omega) (le_refl s) (by omega) true (Equiv.refl _) Bo To
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals clear B hG hH2 ks_H L_H
  · intro i hi; dsimp only [Bo]; split_ifs <;> omega
  · intro i hi; dsimp only [To]; omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo] at he; split_ifs at he <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [To] at he; omega
  · intro i hi j hj; dsimp only [Bo]; simp; split_ifs <;> omega
  · intro i hi j hj; dsimp only [To]; simp; omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo, To] at he; split_ifs at he <;> omega
  · intro i hi j hj; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro j1 h1 j2 h2 he; dsimp only [To] at he; simp at he; omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo] at he; simp at he; split_ifs at he <;> omega
  · intro i1 h1 i2 h2 he; simp [h1, h2] at he; omega
  · intro j hj i hi; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro j hj i hi; dsimp only [To]; simp [hi]; omega
  · intro i1 h1 i2 h2; dsimp only [Bo]; simp [h2]; split_ifs <;> omega
  · intro i hi; dsimp only [Bo]; simp; split_ifs <;> omega
  · intro i hi; simp [hi]; omega
  · intro i hi u hu hu2; dsimp only [Bo]; simp; split_ifs <;> omega
  · intro i hi u hu hu2; simp [hi]; omega

private def p4vF5 : ℕ → ℕ | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | n => n
private def p4iF5 : ℕ → ℕ | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1 | n => n
private def boF5 : ℕ → ℕ | 0 => 2 | 1 => 7 | 2 => 3 | _ => 1
private def toF5 : ℕ → ℕ | 0 => 2 | 1 => 1 | 2 => 3 | _ => 4

private lemma f5_b1 : ∀ i < 4, 1 ≤ boF5 i ∧ boF5 i ≤ 4 + 3 := by decide
private lemma f5_b2 : ∀ i < 4, 1 ≤ toF5 i ∧ toF5 i ≤ 4 + 3 := by decide
private lemma f5_b3 : ∀ i1 < 4, ∀ i2 < 4, boF5 i1 = boF5 i2 → i1 = i2 := by decide
private lemma f5_b4 : ∀ i1 < 4, ∀ i2 < 4, toF5 i1 = toF5 i2 → i1 = i2 := by decide
private lemma f5_b5 : ∀ i < 4, ∀ j < 3, boF5 i ≠ (if true then 4 + 3 - 1 - j else 4 + 3 - j) := by decide
private lemma f5_b6 : ∀ i < 4, ∀ j < 3, toF5 i ≠ (if true then 4 + 3 - j else 4 + 3 - 1 - j) := by decide
private lemma f5_b7 : ∀ i1 < 4, ∀ i2 < 4, boF5 i1 + toF5 i1 = boF5 i2 + toF5 i2 → i1 = i2 := by decide
private lemma f5_b8 : ∀ i < 4, ∀ j < 3, boF5 i + toF5 i ≠ 2 * (4 + 3) - 1 - 2 * j := by decide
private lemma f5_b9 : ∀ j1 < 3, ∀ j2 < 3, toF5 j1 + (if true then 4 + 3 - 1 - j1 else 4 + 3 - j1) = toF5 j2 + (if true then 4 + 3 - 1 - j2 else 4 + 3 - j2) → j1 = j2 := by decide
private lemma f5_11 : ∀ i1 < 4, ∀ i2 < 4, (p4vF5 i1 : ℤ) - (boF5 i1 : ℤ) = (p4vF5 i2 : ℤ) - (boF5 i2 : ℤ) → i1 = i2 := by decide
private lemma f5_12 : ∀ i1 < 4, ∀ i2 < 4, (p4vF5 i1 : ℤ) - ((if i1 < 3 then (if true then 4 + 3 - i1 else 4 + 3 - 1 - i1) else toF5 i1 : ℕ) : ℤ) = (p4vF5 i2 : ℤ) - ((if i2 < 3 then (if true then 4 + 3 - i2 else 4 + 3 - 1 - i2) else toF5 i2 : ℕ) : ℤ) → i1 = i2 := by decide
private lemma f5_13 : ∀ j < 3, ∀ i < 4, -((toF5 j + (if true then 4 + 3 - 1 - j else 4 + 3 - j) : ℕ) : ℤ) ≠ (p4vF5 i : ℤ) - (boF5 i : ℤ) := by decide
private lemma f5_14 : ∀ j < 3, ∀ i < 4, -((toF5 j + (if true then 4 + 3 - 1 - j else 4 + 3 - j) : ℕ) : ℤ) < 8 + (p4vF5 i : ℤ) - ((if i < 3 then (if true then 4 + 3 - i else 4 + 3 - 1 - i) else toF5 i : ℕ) : ℤ) := by decide
private lemma f5_15 : ∀ i1 < 4, ∀ i2 < 4, (p4vF5 i1 : ℤ) - (boF5 i1 : ℤ) < 8 + (p4vF5 i2 : ℤ) - ((if i2 < 3 then (if true then 4 + 3 - i2 else 4 + 3 - 1 - i2) else toF5 i2 : ℕ) : ℤ) := by decide
private lemma f5_16 : ∀ i < 4, (p4vF5 i : ℤ) - (boF5 i : ℤ) ≤ 1 := by decide
private lemma f5_17 : ∀ i < 4, (p4vF5 i : ℤ) - ((if i < 3 then (if true then 4 + 3 - i else 4 + 3 - 1 - i) else toF5 i : ℕ) : ℤ) ≤ 0 := by decide

/-- Formula 5: `f5 = 1, s = 4, q = 3` (`K = 7`, `Dual U'(3)` at `C_7`). -/
lemma RegCBase.formula_f5_1_s4 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (hx0_8 : 8 ≤ x0) (_hs_p1 : 4 ≤ p1 - 2) (hs_p2 : x0 + 4 ≤ p1 + p2) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - 4)) 3 ++ List.replicate 1 5) (List.replicate 3 7) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge
  let perm4 : Fin p2 ≃ Fin p2 :=
    { toFun := fun x => ⟨p4vF5 x.1, by cases hx : x.1 with | zero => simp [p4vF5]; omega | succ n => cases n with | zero => simp [p4vF5]; omega | succ n => cases n with | zero => simp [p4vF5]; omega | succ n => cases n with | zero => simp [p4vF5]; omega | succ n => have := x.2; simp [p4vF5]; omega⟩
      invFun := fun x => ⟨p4iF5 x.1, by cases hx : x.1 with | zero => simp [p4iF5]; omega | succ n => cases n with | zero => simp [p4iF5]; omega | succ n => cases n with | zero => simp [p4iF5]; omega | succ n => cases n with | zero => simp [p4iF5]; omega | succ n => have := x.2; simp [p4iF5]; omega⟩
      left_inv := fun ⟨v, hv⟩ => by ext; cases v with | zero => rfl | succ n => cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n => rfl
      right_inv := fun ⟨v, hv⟩ => by ext; cases v with | zero => rfl | succ n => cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n => rfl }
  have hpe : ∀ i (hi : i < p2), (perm4 ⟨i, hi⟩).1 = p4vF5 i := fun _ _ => rfl
  have hpu : ∀ u (hu : 4 ≤ u) (hu2 : u < p2), (perm4 ⟨u, hu2⟩).1 = u := fun u hu hu2 => by
    rw [hpe]; cases u with | zero => omega | succ n => cases n with | zero => omega | succ n => cases n with | zero => omega | succ n => cases n with | zero => omega | succ n => rfl
  refine B.stretch_k2 hG hH2 4 3 (by decide) (by decide) (by omega) true perm4 boF5 toF5
    f5_b1 f5_b2 f5_b3 f5_b4 f5_b5 f5_b6 f5_b7 f5_b8 f5_b9
    (fun i1 h1 i2 h2 he => f5_11 i1 h1 i2 h2 (by simpa only [hpe] using he))
    (fun i1 h1 i2 h2 he => f5_12 i1 h1 i2 h2 (by simpa only [hpe] using he))
    (fun j hj i hi => by simpa only [hpe] using f5_13 j hj i hi)
    (fun j hj i hi => by have := f5_14 j hj i hi; rw [hpe]; omega)
    (fun i1 h1 i2 h2 => by have := f5_15 i1 h1 i2 h2; rw [hpe, hpe]; omega)
    (fun i hi => by have := f5_16 i hi; rw [hpe]; omega)
    (fun i hi => by have := f5_17 i hi; rw [hpe]; omega)
    (fun i hi u hu hu2 => by have := f5_16 i hi; rw [hpe, hpu u hu hu2]; omega)
    (fun i hi u hu hu2 => by have := f5_17 i hi; rw [hpe, hpu u hu hu2]; omega)

set_option maxHeartbeats 800000 in
/-- Formula 6: `f5 = 1, s ≥ 6` EVEN (`q = s - 1` odd, `K = 2*s - 1`, `Dual U'(q)` at `C_7`)!
    `Bo = [K, s-1, ..., 1]`, `To = move([s-1..1], src, 0) ++ [s]` where `src = s/2 - 1` if `s % 4 = 2` else `s/2`! -/
lemma RegCBase.formula_f5_1_even {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (s : ℕ) (hs6 : 6 ≤ s) (hsev : s % 2 = 0) (hs_p1 : s ≤ p1 - 2) (hs_p2 : x0 + s ≤ p1 + p2) :
    HasStateU (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate 1 5) (List.replicate (s - 1) 7) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge; have hx0e := B.hx0_even
  let q := s - 1
  let src := if s % 4 = 2 then s / 2 - 1 else s / 2
  have hsrc_rng : 2 ≤ src ∧ src ≤ s - 2 ∧ (s % 4 = 2 → 2 * src + 2 = s) ∧ (s % 4 ≠ 2 → 2 * src = s) ∧ (2 * src + 1 ≠ s) := by
    dsimp only [src]; split_ifs <;> omega
  clear_value src
  -- `Bo i`: `i = 0 => 2*s - 1`, `i ≥ 1 => s - i`!
  -- `To i`: `i = 0 => s - 1 - src`, `1 ≤ i ≤ src => s - i`, `src < i < q => s - 1 - i`, `i = q => s`!
  let Bo : ℕ → ℕ := fun i => if i = 0 then 2 * s - 1 else s - i
  let To : ℕ → ℕ := fun i =>
    if i = 0 then s - 1 - src
    else if i ≤ src then s - i
    else if i < q then s - 1 - i
    else s
  have hsq : s + q = 2 * s - 1 := by omega
  have hsq1 : s - q = 1 := by omega
  have hgoal := B.stretch_k2 hG hH2 s q (by omega) (by omega) (by omega) true (Equiv.refl _) Bo To
  rw [hsq1] at hgoal
  refine hgoal ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals clear hgoal B hG hH2 ks_H L_H
  · intro i hi; dsimp only [Bo]; split_ifs <;> omega
  · intro i hi; dsimp only [To]; split_ifs <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo] at he; split_ifs at he <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [To] at he; split_ifs at he <;> omega
  · intro i hi j hj; dsimp only [Bo]; simp; split_ifs <;> omega
  · intro i hi j hj; dsimp only [To]; simp; split_ifs <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo, To] at he; split_ifs at he <;> omega
  · intro i hi j hj; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro j1 h1 j2 h2 he; dsimp only [To] at he; simp at he; split_ifs at he <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [Bo] at he; simp at he; split_ifs at he <;> omega
  · intro i1 h1 i2 h2 he; dsimp only [To] at he; simp at he; split_ifs at he <;> omega
  · intro j hj i hi; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro j hj i hi; dsimp only [To]; simp; split_ifs <;> omega
  · intro i1 h1 i2 h2; dsimp only [Bo, To]; simp; split_ifs <;> omega
  · intro i hi; dsimp only [Bo]; simp; split_ifs <;> omega
  · intro i hi; dsimp only [To]; simp; split_ifs <;> omega
  · intro i hi u hu hu2; dsimp only [Bo]; simp; split_ifs <;> omega
  · intro i hi u hu hu2; dsimp only [To]; simp; split_ifs <;> omega

-- Helper to lengthen `HasStateU ks_free (List.replicate q L0)` to `HasCycleGDL (ks_free ++ qs)`!
private lemma lengthen_from_L0 {ks_free qs : List ℕ} (L0 : ℕ)
    (hge : ∀ k ∈ qs, L0 ≤ k ∧ (k - L0) % 2 = 0)
    (hU : HasStateU ks_free (List.replicate qs.length L0)) :
    HasCycleGDL (ks_free ++ qs) := by
  let os := sortDesc qs
  have hperm : os.Perm qs := sortDesc_perm qs
  have hlen : os.length = qs.length := hperm.length_eq
  have hge_os : ∀ k ∈ os, L0 ≤ k ∧ (k - L0) % 2 = 0 := fun k hk => hge k (hperm.subset hk)
  let es := os.map (fun k => (k - L0) / 2)
  have hpw : es.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]; exact (sortDesc_pairwise qs).imp (fun {a b} hab => by omega)
  have hzip : List.zipWith (fun a e => a + 2 * e) (List.replicate os.length L0) es = os := by
    suffices ∀ l : List ℕ, (∀ k ∈ l, L0 ≤ k ∧ (k - L0) % 2 = 0) →
        List.zipWith (fun a e => a + 2 * e) (List.replicate l.length L0) (l.map fun k => (k - L0) / 2) = l from
      this os hge_os
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      have htl : ∀ k ∈ tl, L0 ≤ k ∧ (k - L0) % 2 = 0 := fun k hk => hl k (List.mem_cons_of_mem a hk)
      simp only [List.length_cons, List.replicate_succ, List.map_cons, List.zipWith_cons_cons]
      exact congrArg₂ List.cons (by omega) (ih htl)
  have hU' : HasStateU ks_free (List.replicate os.length L0) := by rwa [hlen]
  have hG := theorem_u_lengthen es.sum ks_free (List.replicate os.length L0) es (le_refl _) (by simp [es]) hpw hU'
  rw [hzip] at hG
  exact hasCycleGDL_of_perm (List.Perm.append_left ks_free hperm) hG

/-- **MASTER REGIME C SOLVER**: Given ANY verified `RegCBase ks_H p1 p2 L_H x0` and ANY `odd5` (all odd `≥ 5`)
    with `odd5.length ≤ p1 - 2` and `x0 + odd5.length ≤ p1 + p2`, produces `HasCycleGDL`! -/
lemma RegCBase.solve_odd5 {ks_H : List ℕ} {p1 p2 L_H x0 : ℕ}
    (B : RegCBase ks_H p1 p2 L_H x0) (hG : HasCycleGDL ks_H) (hH2 : ∀ L ∈ ks_H, 2 ≤ L)
    (hx0_8 : 8 ≤ x0) (odd5 : List ℕ) (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hs1 : odd5.length ≤ p1 - 2) (hs2 : x0 + odd5.length ≤ p1 + p2) :
    HasCycleGDL (ks_H ++ List.replicate (p1 + p2 - odd5.length) 3 ++ odd5) := by
  have hp1 := B.hp1_ge; have hp2 := B.hp2_ge; have hx0 := B.hx0_ge
  let s := odd5.length
  have hnf3 : p1 + p2 - s = p1 + (p2 - s) := by omega
  rw [hnf3]
  by_cases hs0 : s = 0
  · have hnil : odd5 = [] := List.eq_nil_of_length_eq_zero hs0
    subst hnil; simpa [s] using B.toGDL hG
  · -- Partition `odd5` into `f5` copies of `5` and `qs` (all odd `≥ 7`)!
    let qs := odd5.filter (fun L => decide (7 ≤ L))
    let f5s := odd5.filter (fun L => !decide (7 ≤ L))
    have hperm_split : odd5.Perm (f5s ++ qs) := by
      suffices ∀ l : List ℕ, l.Perm (l.filter (fun L => !decide (7 ≤ L)) ++ l.filter (fun L => decide (7 ≤ L))) from
        this odd5
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        by_cases h7 : 7 ≤ a
        · simp only [List.filter_cons, decide_eq_true h7, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact (List.Perm.cons a ih).trans (List.perm_middle.symm)
        · simp only [List.filter_cons, decide_eq_false h7, Bool.not_false, ↓reduceIte, List.cons_append]
          exact List.Perm.cons a ih
    have hf5s_eq : f5s = List.replicate f5s.length 5 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_filter.mp hx with ⟨hmem, hnot⟩
      have := hodd x hmem; simp at hnot; omega
    have hqs_ge7 : ∀ L ∈ qs, 7 ≤ L ∧ L % 2 = 1 := fun L hL => by
      rcases List.mem_filter.mp hL with ⟨hmem, h7⟩
      have := hodd L hmem; simp at h7; omega
    let q := qs.length
    have hlen_sum : f5s.length + q = s := by
      have := hperm_split.length_eq; simp at this; omega
    have hf5_len : f5s.length = s - q := by omega
    have hgoal_of_qs : HasCycleGDL (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5 ++ qs) →
        HasCycleGDL (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ odd5) := by
      intro hres
      have hp : (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ List.replicate (s - q) 5 ++ qs).Perm
          (ks_H ++ List.replicate (p1 + (p2 - s)) 3 ++ odd5) := by
        rw [List.append_assoc, ← hf5_len, ← hf5s_eq]
        exact List.Perm.append_left _ hperm_split.symm
      exact hasCycleGDL_of_perm hp hres
    -- Dispatch across the 6 closed-form cases!
    by_cases hcond1 : q = 0 ∨ q + 2 ≤ s ∨ (q + 1 = s ∧ s % 2 = 1)
    · apply hgoal_of_qs
      exact lengthen_from_L0 5 (fun L hL => by have := hqs_ge7 L hL; omega)
        (B.formula_k1 hG s q (by omega) (by omega) hs1 hs2 hcond1)
    · -- Remaining cases: `(s = 1, q = 1)`, `(s = 2, q = 1)`, `(q = s ≥ 2)`, `(q = s - 1, s ≥ 4 even)`!
      by_cases hs_1 : s = 1
      · have hq1 : q = 1 := by omega
        have hqs_cons : ∃ L, qs = [L] := by
          cases hq : qs with | nil => simp [q, hq] at hq1 | cons L tl =>
            cases tl with | nil => exact ⟨L, rfl⟩ | cons _ _ => simp [q, hq] at hq1
        rcases hqs_cons with ⟨L, hL_eq⟩
        have hL7 := hqs_ge7 L (by rw [hL_eq]; simp)
        apply hgoal_of_qs
        rw [show s - q = 0 by omega, List.replicate_zero, List.append_nil, hs_1]
        by_cases h7 : L = 7
        · rw [hL_eq, h7]; exact B.stretch_s1_l7 hG (by omega)
        · have hU9 := B.stretch_s1_l9 hG (by omega)
          have hG9 := lengthen_from_L0 9 (qs := [L]) (fun x hx => by simp at hx; subst hx; omega) (by simpa using hU9)
          rwa [hL_eq]
      · by_cases hs2q1 : s = 2 ∧ q = 1
        · rcases hs2q1 with ⟨hs_2, hq_1⟩
          apply hgoal_of_qs
          rw [hs_2, hq_1]
          have hU := B.formula_s2_q1 hG hH2 (by omega)
          exact lengthen_from_L0 7 (fun L hL => by have := hqs_ge7 L hL; omega) (by simpa [q, hq_1] using hU)
        · by_cases hqs : q = s
          · apply hgoal_of_qs
            rw [show s - q = 0 by omega]
            by_cases hsev : s % 2 = 0
            · have hU := B.formula_f5_0_even hG hH2 s (by omega) hsev hs1 hs2
              exact lengthen_from_L0 7 (fun L hL => by have := hqs_ge7 L hL; omega) (by simpa [q, hqs] using hU)
            · have hU := B.formula_f5_0_odd hG hH2 s (by omega) (by omega) hs1 hs2
              exact lengthen_from_L0 7 (fun L hL => by have := hqs_ge7 L hL; omega) (by simpa [q, hqs] using hU)
          · -- Must be `q = s - 1` and `s ≥ 4` even!
            have hq_sm1 : q = s - 1 := by omega
            have hsev : s % 2 = 0 := by omega
            have hs4 : 4 ≤ s := by omega
            apply hgoal_of_qs
            rw [show s - q = 1 by omega]
            by_cases hs_4 : s = 4
            · rw [hs_4]
              have hq3 : qs.length = 3 := by omega
              have hU := B.formula_f5_1_s4 hG hH2 hx0_8 (by omega) (by omega)
              exact lengthen_from_L0 7 (fun L hL => by have := hqs_ge7 L hL; omega) (by rwa [hq3])
            · have hU := B.formula_f5_1_even hG hH2 s (by omega) hsev hs1 hs2
              exact lengthen_from_L0 7 (fun L hL => by have := hqs_ge7 L hL; omega) (by simpa [q, hq_sm1] using hU)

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

/-- Universal `RegCBaseSpec` solver: turns ANY verified `RegCBaseSpec` into `CoreGoal c t3 odd5`! -/
lemma solve_of_regC
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    (sp : RegCBaseSpec) (hchk : checkRegCBaseBool sp = true)
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hH_ok : validH c (sp.h : ℤ) = true)
    (k : ℕ)
    (hn_eq : t3 + odd5.length = sp.p1_0 + sp.p2_0 + 2 * sp.step * k + (if c = 1 then sp.h / 3 else (sp.h - 4) / 3))
    (hx0_8 : 8 ≤ (if sp.hs ≤ 1 then sp.p1_0 + sp.step * k + sp.h else sp.p1_0 + sp.step * k))
    (hs1 : odd5.length ≤ sp.p1_0 + sp.step * k - 2)
    (hs2 : (if sp.hs ≤ 1 then sp.p1_0 + sp.step * k + sp.h else sp.p1_0 + sp.step * k) + odd5.length ≤ (sp.p1_0 + sp.step * k) + (sp.p2_0 + sp.step * k)) :
    CoreGoal c t3 odd5 := by
  rcases hasCycleGDL_of_validH h4 hC1 hC2 hc hH_ok with ⟨ks_H, hG, hH2, hHsum, hHcat⟩
  rcases regCBase_of_check sp hchk hHsum k with ⟨B⟩
  have hGDL := B.solve_odd5 hG hH2 hx0_8 odd5 hodd hs1 hs2
  have hrep := hHcat ((sp.p1_0 + sp.step * k) + (sp.p2_0 + sp.step * k) - odd5.length)
  unfold CoreGoal
  have h2sk : sp.step * k + sp.step * k = 2 * sp.step * k := by ring
  rcases hc with rfl | rfl
  · simp only [↓reduceIte] at hrep hn_eq ⊢
    have : sp.h / 3 + (sp.p1_0 + sp.step * k + (sp.p2_0 + sp.step * k) - odd5.length) = t3 := by omega
    rw [this] at hrep; rwa [hrep]
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hrep hn_eq ⊢
    have : (sp.h - 4) / 3 + (sp.p1_0 + sp.step * k + (sp.p2_0 + sp.step * k) - odd5.length) = t3 := by omega
    rw [this] at hrep; rw [← List.cons_append, hrep]; exact hGDL

def checkRegC24Universal (rcSpecs : List RegCBaseSpec) : Bool :=
  decide (rcSpecs.length = 24) &&
  (List.range 2).all (fun ci =>
    let c := ci + 1
    (List.range 12).all fun r12 =>
      match rcSpecs[ci * 12 + r12]? with
      | none => false
      | some sp =>
        let sh := if c == 1 then sp.h / 3 else (sp.h - 4) / 3
        let n0 := sp.p1_0 + sp.p2_0 + sh
        let hsh := if sp.hs ≤ 1 then sp.h else 0
        validH c (sp.h : ℤ) &&
        decide (sp.step = 6) &&
        decide (n0 ≤ 74) &&
        decide (n0 % 12 = r12) &&
        decide (8 ≤ sp.p1_0 + hsh) &&
        decide (n0 + 4 ≤ 2 * sp.p1_0 + 36) &&
        decide (n0 + 2 * hsh ≤ 2 * sp.p2_0 + 36))

/-- Check a table of `(n, cs)` pairs for Case 1 (`n * C_3`) or Case 2 (`C_4 + n * C_3`). -/
def checkSmallNC3 (c : ℕ) (tbl : List (ℕ × List (List ℕ))) : Bool :=
  tbl.all fun p =>
    let ks := if c == 1 then List.replicate p.1 3 else 4 :: List.replicate p.1 3
    (p.2.map List.length == ks) && verifyTableBool ks.sum p.2

/-- Check that every `sh` in `rcSpecs` is `0` or in `tbl`, and every `n < 74` is in `tbl` or `≥ n0`. -/
def checkNC3Cov (c : ℕ) (tbl : List (ℕ × List (List ℕ))) (rcSpecs : List RegCBaseSpec) : Bool :=
  let ci := c - 1
  let minN := if c == 1 then 2 else 1
  decide (rcSpecs.length = 24) &&
  (List.range 12).all (fun r12 =>
    match rcSpecs[ci * 12 + r12]? with
    | none => false
    | some sp =>
      let sh := if c == 1 then sp.h / 3 else (sp.h - 4) / 3
      validH c (sp.h : ℤ) &&
      decide ((sp.p1_0 + sp.p2_0 + sh) % 12 = r12) &&
      (decide (sh = 0) || tbl.any (fun p => p.1 == sh))) &&
  (List.range (74 - minN)).all (fun dn =>
    let n := minN + dn
    tbl.any (fun p => p.1 == n) ||
    match rcSpecs[ci * 12 + n % 12]? with
    | none => false
    | some sp =>
      let sh := if c == 1 then sp.h / 3 else (sp.h - 4) / 3
      decide (sp.p1_0 + sp.p2_0 + sh ≤ n))

private lemma hasCycleGDL_of_smallNC3 {c : ℕ} {tbl : List (ℕ × List (List ℕ))}
    (hok : checkSmallNC3 c tbl = true) {n : ℕ} (hany : tbl.any (fun p => p.1 == n) = true) :
    HasCycleGDL (if c = 1 then List.replicate n 3 else 4 :: List.replicate n 3) := by
  rcases List.any_eq_true.mp hany with ⟨⟨m, cs⟩, hmem, hmn⟩
  have hm : m = n := beq_iff_eq.mp hmn
  subst hm
  have hp := List.all_eq_true.mp hok (m, cs) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have h1 := hasCycleGDL_of_verifyTableBool _ cs hp.1 hp.2
  by_cases hc : c = 1
  · subst hc; simpa using h1
  · have hne : (c == 1) = false := beq_false_of_ne hc
    simpa [hc, hne] using h1

lemma hasCycleGDL_nC3_of_tables
    (h4 : HasCycleGDL [4])
    {c : ℕ} (hc : c = 1 ∨ c = 2)
    {tbl : List (ℕ × List (List ℕ))} (htbl : checkSmallNC3 c tbl = true)
    {rcSpecs : List RegCBaseSpec} (hRC : rcSpecs.all checkRegCBaseBool = true)
    (hUniv : checkRegC24Universal rcSpecs = true)
    (hCov : checkNC3Cov c tbl rcSpecs = true)
    {n : ℕ} (hn : (if c = 1 then 2 else 1) ≤ n) :
    HasCycleGDL (if c = 1 then List.replicate n 3 else 4 :: List.replicate n 3) := by
  simp only [checkNC3Cov, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCov
  rcases hCov with ⟨⟨hlen, hsh_ok⟩, hsmall_ok⟩
  have hrc_ge : ∀ sp : RegCBaseSpec, checkRegCBaseBool sp = true →
      let sh := if c == 1 then sp.h / 3 else (sp.h - 4) / 3
      validH c (sp.h : ℤ) = true →
      (sh = 0 ∨ tbl.any (fun p => p.1 == sh) = true) →
      (sp.p1_0 + sp.p2_0 + sh) % 12 = n % 12 →
      sp.step = 6 → sp.p1_0 + sp.p2_0 + sh ≤ n →
      HasCycleGDL (if c = 1 then List.replicate n 3 else 4 :: List.replicate n 3) := by
    intro sp hsp sh hvh hsh_in hmod hst6 hle
    let ks_H := if c = 1 then List.replicate sh 3 else 4 :: List.replicate sh 3
    have hG : HasCycleGDL ks_H := by
      rcases hsh_in with h0 | hin
      · rcases hc with rfl | rfl
        · simp [ks_H, h0]; exact hasCycleGDL_nil
        · simp [ks_H, h0]; exact h4
      · exact hasCycleGDL_of_smallNC3 htbl hin
    have hHsum : ks_H.sum = sp.h := by
      rcases hc with rfl | rfl
      · simp only [validH, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvh
        simp only [ks_H, sh, beq_self_eq_true, ↓reduceIte, List.sum_replicate, smul_eq_mul]; omega
      · simp only [validH, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hvh
        simp only [ks_H, sh, show (2 : ℕ) ≠ 1 by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
    let k := (n - (sp.p1_0 + sp.p2_0 + sh)) / 12
    rcases regCBase_of_check sp hsp hHsum k with ⟨B⟩
    have hres := B.toGDL hG
    have heq_n : sh + (sp.p1_0 + sp.step * k + (sp.p2_0 + sp.step * k)) = n := by rw [hst6]; omega
    rcases hc with rfl | rfl
    · simp only [ks_H, ↓reduceIte, ← List.replicate_add] at hres ⊢; rwa [heq_n] at hres
    · simp only [ks_H, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.cons_append, ← List.replicate_add] at hres ⊢; rwa [heq_n] at hres
  let ci := c - 1
  have hci : ci < 2 := by omega
  have hr12 : n % 12 < 12 := Nat.mod_lt _ (by omega)
  have hidx_lt : ci * 12 + n % 12 < rcSpecs.length := by omega
  have hsp_sh := hsh_ok (n % 12) (List.mem_range.mpr hr12)
  rw [List.getElem?_eq_getElem hidx_lt] at hsp_sh
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsp_sh
  rcases hsp_sh with ⟨⟨hvh, hmod⟩, hsh_in⟩
  set sp := rcSpecs[ci * 12 + n % 12]'hidx_lt
  have hsp_chk := List.all_eq_true.mp hRC sp (List.getElem_mem hidx_lt)
  by_cases h74 : 74 ≤ n
  · simp only [checkRegC24Universal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hUniv
    have hu := hUniv.2 ci (List.mem_range.mpr hci) (n % 12) (List.mem_range.mpr hr12)
    rw [show ci + 1 = c by omega, List.getElem?_eq_getElem hidx_lt] at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    have hst6 : sp.step = 6 := hu.1.1.1.1.1.2
    have hle74 : sp.p1_0 + sp.p2_0 + (if c == 1 then sp.h / 3 else (sp.h - 4) / 3) ≤ 74 := hu.1.1.1.1.2
    exact hrc_ge sp hsp_chk hvh hsh_in hmod hst6 (by omega)
  · have hmin_eq : (if c == 1 then 2 else 1) = (if c = 1 then 2 else 1) := by rcases hc with rfl | rfl <;> rfl
    have hdn : n - (if c == 1 then 2 else 1) < 74 - (if c == 1 then 2 else 1) := by omega
    have hsm := hsmall_ok (n - (if c == 1 then 2 else 1)) (List.mem_range.mpr hdn)
    have hn_eq : (if c == 1 then 2 else 1) + (n - (if c == 1 then 2 else 1)) = n := by omega
    rw [hn_eq] at hsm
    simp only [Bool.or_eq_true] at hsm
    rcases hsm with hin | hbig
    · exact hasCycleGDL_of_smallNC3 htbl hin
    · rw [List.getElem?_eq_getElem hidx_lt] at hbig
      simp only [decide_eq_true_eq] at hbig
      have hst6 : sp.step = 6 := by
        simp only [checkRegC24Universal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hUniv
        have hu := hUniv.2 ci (List.mem_range.mpr hci) (n % 12) (List.mem_range.mpr hr12)
        rw [show ci + 1 = c by omega, List.getElem?_eq_getElem hidx_lt] at hu
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu; exact hu.1.1.1.1.1.2
      exact hrc_ge sp hsp_chk hvh hsh_in hmod hst6 hbig

def unpackBitsList {α : Type} (bits : ℕ) (dec : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | n + 1, w => dec (w % (1 <<< bits)) :: unpackBitsList bits dec n (w >>> bits)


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


/-- Unpack a Lehmer-packed `small_nc3` entry from stream `w`, returning `((n, cycs), w')`. -/
def unpackNC3Lehmer (c n w : ℕ) : (ℕ × List (List ℕ)) × ℕ :=
  let M := (if c == 1 then 0 else 4) + 3 * n
  let (pi, w') := lehmerDec (List.range M) M w
  let cycs := collectCycles pi M M 0
  let c4s := cycs.filter (fun cyc => cyc.length == 4)
  let c3s := cycs.filter (fun cyc => cyc.length != 4)
  ((n, c4s ++ c3s), w')

def toF4' : ℕ → Fin 4 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩

def unpackRegC (n w : ℕ) : List RegCBaseSpec :=
  unpackBitsList 29 (fun v =>
    let p1 := v % 256; let v := v >>> 8; let p2 := v % 256; let v := v >>> 8
    let h := v % 32; let v := v >>> 5; let hs := v % 8; let v := v >>> 3
    let s1 := v % 4; let v := v >>> 2; let s2 := v % 4
    { p1_0 := p1, p2_0 := p2, h := h, hs := hs, s1 := toF4' s1, s2 := toF4' s2, step := if (v >>> 2) % 2 == 1 then 6 else 0 }) n w

def uNC3One (c n w : ℕ) : List (List ℕ) := (unpackNC3Lehmer c n w).1.2
def uN1 (n w : ℕ) := uNC3One 1 n w
def uN2 (n w : ℕ) := uNC3One 2 n w

private lemma all_app {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp [ha, hb]

def rc24Tbl (c : ℕ) : List (ℕ × ℕ) :=
  if c == 1 then [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)] else [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]

def checkRegC24Exact (rcSpecs : List RegCBaseSpec) : Bool :=
  decide (rcSpecs.length = 24) &&
  (List.range 2).all fun ci =>
    let c := ci + 1
    (List.range 12).all fun r12 =>
      match rcSpecs[ci * 12 + r12]? with
      | none => false
      | some sp =>
        let p := (rc24Tbl c).getD r12 (74, 36)
        let sh := if c == 1 then sp.h / 3 else (sp.h - 4) / 3
        let n0 := sp.p1_0 + sp.p2_0 + sh
        let hsh := if sp.hs ≤ 1 then sp.h else 0
        validH c (sp.h : ℤ) &&
        decide (sp.step = 6) &&
        decide (n0 = p.1) &&
        decide (n0 % 12 = r12) &&
        decide (8 ≤ sp.p1_0 + hsh) &&
        decide (n0 + 4 ≤ 2 * sp.p1_0 + p.2) &&
        decide (n0 + 2 * hsh ≤ 2 * sp.p2_0 + p.2)

lemma solve_of_regC_exact
    (h4 : HasCycleGDL [4])
    (hC1 : ∀ n, 2 ≤ n → HasCycleGDL (List.replicate n 3))
    (hC2 : ∀ n, 1 ≤ n → HasCycleGDL (4 :: List.replicate n 3))
    {rcSpecs : List RegCBaseSpec} (hRC : rcSpecs.all checkRegCBaseBool = true)
    (hEx : checkRegC24Exact rcSpecs = true)
    {c t3 : ℕ} (hc : c = 1 ∨ c = 2) {odd5 : List ℕ} (hodd : ∀ L ∈ odd5, 5 ≤ L ∧ L % 2 = 1)
    (hcond : let p := (rc24Tbl c).getD ((t3 + odd5.length) % 12) (74, 36); p.1 ≤ t3 + odd5.length ∧ odd5.length + p.2 ≤ t3) :
    CoreGoal c t3 odd5 := by
  simp only [checkRegC24Exact, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hEx
  rcases hEx with ⟨hlen, hall⟩
  let ci := c - 1
  have hci : ci < 2 := by omega
  have hci1 : ci + 1 = c := by omega
  let r12 := (t3 + odd5.length) % 12
  have hr12 : r12 < 12 := Nat.mod_lt _ (by omega)
  have hidx_lt : ci * 12 + r12 < rcSpecs.length := by omega
  have hsp_ok := hall ci (List.mem_range.mpr hci) r12 (List.mem_range.mpr hr12)
  rw [hci1, List.getElem?_eq_getElem hidx_lt] at hsp_ok
  dsimp only at hsp_ok hcond
  change ((rc24Tbl c).getD r12 (74, 36)).1 ≤ t3 + odd5.length ∧ odd5.length + ((rc24Tbl c).getD r12 (74, 36)).2 ≤ t3 at hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp_ok
  rcases hsp_ok with ⟨⟨⟨⟨⟨⟨hvh, hstep6⟩, hn0_eq⟩, hn0_m12⟩, hx0_8⟩, hp1_m⟩, hp2_m⟩
  set sp := rcSpecs[ci * 12 + r12]'hidx_lt
  have hchk := List.all_eq_true.mp hRC sp (List.getElem_mem hidx_lt)
  let sh := if c == 1 then sp.h / 3 else (sp.h - 4) / 3
  let n0 := sp.p1_0 + sp.p2_0 + sh
  let k := (t3 + odd5.length - n0) / 12
  have hsh_eq : sh = (if c = 1 then sp.h / 3 else (sp.h - 4) / 3) := by
    rcases hc with rfl | rfl <;> simp [sh]
  have hk12 : n0 + 12 * k = t3 + odd5.length := by
    have h1 := hcond.1; dsimp only [n0, k, sh, r12] at hn0_eq hn0_m12 h1 ⊢; omega
  have h1m : n0 + 4 ≤ 2 * sp.p1_0 + ((rc24Tbl c).getD r12 (74, 36)).2 := hp1_m
  have hp2_bound : (if sp.hs ≤ 1 then sp.p1_0 + 6 * k + sp.h else sp.p1_0 + 6 * k) + odd5.length ≤
      (sp.p1_0 + 6 * k) + (sp.p2_0 + 6 * k) := by
    have h2m : n0 + 2 * (if sp.hs ≤ 1 then sp.h else 0) ≤ 2 * sp.p2_0 + ((rc24Tbl c).getD r12 (74, 36)).2 := hp2_m
    have h2 := hcond.2
    by_cases hhs : sp.hs ≤ 1 <;> simp only [hhs, ↓reduceIte] at h2m ⊢ <;> omega
  refine solve_of_regC h4 hC1 hC2 sp hchk hc hodd hvh k (by rw [hstep6, ← hsh_eq]; omega)
    (by rw [hstep6]; split_ifs at hx0_8 ⊢ <;> omega) (by rw [hstep6]; have h2 := hcond.2; omega) (by rw [hstep6]; exact hp2_bound)

private lemma hbase_4 : HasCycleGDL [4] := hasCycleGDL_of_verifyTableBool [4] [[0,2,3,1]] (by decide) (by decide)

def regC24_0 := unpackRegC 2 0x29001a191291617
def regC24_1 := unpackRegC 2 0x29003a2d12f2223
def regC24_2 := unpackRegC 2 0x290022191291213
def regC24_3 := unpackRegC 2 0x290032251291611
def regC24_4 := unpackRegC 2 0x2900222112f221d
def regC24_5 := unpackRegC 2 0x290026211291813
def regC24_6 := unpackRegC 2 0x22881a1914d111c
def regC24_7 := unpackRegC 2 0x228816211471312
def regC24_8 := unpackRegC 2 0x2294222d1470b10
def regC24_9 := unpackRegC 2 0x22881a2514d171c
def regC24_10 := unpackRegC 2 0x228822211470d12
def regC24_11 := unpackRegC 2 0x22942e2d1471110
def regC24Specs : List RegCBaseSpec := regC24_0 ++ regC24_1 ++ regC24_2 ++ regC24_3 ++ regC24_4 ++ regC24_5 ++ regC24_6 ++ regC24_7 ++ regC24_8 ++ regC24_9 ++ regC24_10 ++ regC24_11
def nc3_1_0 := [(2,uN1 2 0x67),(3,uN1 3 0x528e6),(4,uN1 4 0x3feef63),(5,uN1 5 0x7e89f558ae)]
def nc3_1_1 := [(6,uN1 6 0x1225e962e54208),(7,uN1 7 0x16c9de8478ae6ad8e),(8,uN1 8 0x490a6ee9d89ddab81e52),(9,uN1 9 0x232d334cec05b3f4fef29ac7)]
def nc3_1_2 := [(10,uN1 10 0xd13e040706c476514eafcf895a1),(11,uN1 11 0x56cfbfa5575410fa537a0b571e0bef2),(12,uN1 12 0x445309886e6664039981a63df59f861f061),(13,uN1 13 0x392ab8ba810c2bc839696e214e49e35e902d6f5)]
def nc3_1_3 := [(14,uN1 14 0x3c1580ba8647485c463b47fb98113861c725630e78f),(15,uN1 15 0x4e0ea0ad8059bbaf52f7ea5441e1a9afd59e265f7862ab3),(16,uN1 16 0x7b9a69defc2166b5086acdbc089b1f768e098848fcd259ee7f1),(17,uN1 17 0xeba8f8b98ad088cd3a349fe517b6a5e7523d90144475251c4bfef93)]
def nc3_1_4 := [(18,uN1 18 0x217277f64d211358817317578f108d3ecaafd0dd169d88c77b28267c0be5),(19,uN1 19 0x59996c6eb6d4398d5d17f0aa50bdef5e9c6f402df5973dd4ac9d4c0077017973)]
def nc3_1_5 := [(20,uN1 20 0x118b5727ef29e8174841a0bcfa6fb3d1fe4cbb65a62125a1ed4c4a1d901bc734e6a9f),(21,uN1 21 0x3fc8f1dc3c9e259131b0f0b6352a3331dad8356b88a9ab311a0d44e1ac7c7a9ed575aee7d)]
def nc3_1_6 := [(22,uN1 22 0x10b395943e5fa40e6ba77f44a0279b52e567685f0568863fd9c54c262d046d5250910ca3d1e8b1),(23,uN1 23 0x501d2eb4c4a232120a1273fb292df93c45d91e88b60f8ac65deeae410d11394bc1d3a91ec2b7f88e63)]
def nc3_1_7 := [(24,uN1 24 0x1b5705796694440f95b9fb44b2886f27c624502bb82f97de061034aa2237a15f0dbf2b3d689de35aac1af39),(26,uN1 26 0x49934972874022a578a4b81452bf2005a41b1960f71d2cd47dc85e7869add7e3ab7d49451cdff9086a9d2a2e1a6fcadb)]
def nc3_1_8 := [(27,uN1 27 0xa472132f2bd8408352e2546b72e608f4fa6e8ba29db5c4deca2b2a6436daebc4066240a792ee8c76a8570981694fb3f28bb0),(28,uN1 28 0x13958df4743d859ee98d847b75642fc1ca35eb1a3e6fdd3c53f30702da33ef939c10dfbb0f8b9f7c739da0e06eaf769a71e931859c)]
def nc3_1_9 := [(30,uN1 30 0x7fc144aa2685478f182faeb5dc272e014eb498e76ec5e0af295727a6a56914d81d965b3f125c7be09f132fcf533eaf955f9a1143cb9bfec818f),(31,uN1 31 0x1b41ab5b4f02e588621822efd792a17fabd3d04056638bbe83521430ff9c6acff4db7c517ded7ef85b92ee83998d5542a8d042b3fc666302130359d2)]
def nc3_1_10 := [(32,uN1 32 0x11761fb7c64b061de7188e4a9907dde70c8351f4d3fb74b35d82bb6c416430712ec637b6729b80794238b8a6ffcf4704e724e48a55158aae9c4cc80ff5464),(34,uN1 34 0x4462d40b5a2c8b0f1c0de26ac03e8c4061bbab0f514f455d31f94a4776e9dfd2136f432c24bcfa1267980f3bf9798e37121b1e6b15bec41527d9e700504c37c7e2dfa63)]
def nc3_1_11 := [(36,uN1 36 0x55b12f7bc10c533589468e4abdf2cffb2753b7917cc8c80678360a837c640267e5257cfca1d3a8aa70eab4716dea0a96c471102df7906654980feea5da7b527e56fee09cf4282114a),(38,uN1 38 0x95a71835276a3e603b2e3fee983e93dd4ffd8794f9ffc0e358477cc17877515102f129851cd570c67749fcb035178ff586cb72f1699a2a1d1b16e93eda0160f98a942be1362adf3d11802f88337)]
def nc3_1_12 := [(39,uN1 39 0x316449307b31bae099b1952a618c82653884f45ecc8109a934160319e000eb4c3b685e3ab526e28a964524c0333089d97bf8b660d2046d1c379791c4194d42a317e80b8840432b9edc715a228df04339)]
def nc3_1_13 := [(44,uN1 44 0x1355bb04be109de4326575ed27c75c15a524891f0144d8b564bdf6748571b23153c2a39131331281258a39b15557be72abdc220981251440f88f4eb68f98ed3c7bf4bba2e9beff7bb860826b7b0f70639144a66a67a8a3f862830acefdd)]
def nc3_1_14 := [(50,uN1 50 0x1d07da7ecb62cbddc2a166afb4cb7e402db5f32a6735a71fbdef62a8877697397f08d28515d98de29683b6af785ba3f9ce57a4ed325dd380f4975c917779b6b2608e588c33786aa04373971bf45262c6d53c0d2f29d1f8e4c38c133a089134e134fc3b76e33ddb3d69fe35ec9eb)]
def nc3_1_15 := [(56,uN1 56 0x17932fa79d3a42e8ec378d7be336a6db71f89745d530ac65ddbb380237b46ec66964b7952902147fd2e23475cfa0f57ccc6a1b25c4fae49adfa3b63cbaecc48aedcf222e805750c59d07820c95315aefb434d82293b310c67dec6243ee0c87bb9410982f39037efa0c7387414015ec76e914d43931f3b10a8b088bc77819)]
def nc3_1_16 := [(62,uN1 62 0x83700bbaa0017902770e4bd2ff7bb23a9882cd48db517d3fce6c27dcbe23041f37bcc59b46f260eadaef3af01b35c8f65747d795ac5e2e96257cb59f6e54854ff437fcf51bafc56093abe36ae816985c169efbc88ebb346aec5a8c929a0147b5650384532d6e58c9a90664a7af168dec06b4c3254dd991e2dba3b600045cf9e6dab298454de38cea89ee91e57354f)]
def smallNC3_1 := nc3_1_0 ++ nc3_1_1 ++ nc3_1_2 ++ nc3_1_3 ++ nc3_1_4 ++ nc3_1_5 ++ nc3_1_6 ++ nc3_1_7 ++ nc3_1_8 ++ nc3_1_9 ++ nc3_1_10 ++ nc3_1_11 ++ nc3_1_12 ++ nc3_1_13 ++ nc3_1_14 ++ nc3_1_15 ++ nc3_1_16
def nc3_2_0 := [(1,uN2 1 0xb77),(2,uN2 2 0x20faa1),(3,uN2 3 0x16096c391),(4,uN2 4 0xf801204d92c)]
def nc3_2_1 := [(5,uN2 5 0xad7028d01da62e),(6,uN2 6 0x37d84cf8d063172b39),(7,uN2 7 0x5d46068f9669ea33be13d),(8,uN2 8 0x2fc98db66fe4063f92f8f7ddf)]
def nc3_2_2 := [(9,uN2 9 0x13a7ce4017e21991e79a44f7481ef),(10,uN2 10 0xb492e964aded107d5d315743eaafb19a),(11,uN2 11 0x744416a022de03aadca4c42e6e9597b2e322),(12,uN2 12 0x8eeacaf8f4b043371eb6d1c0dd646fb15c4856c0)]
def nc3_2_3 := [(13,uN2 13 0x5667666b76a8e6b7f4d58b00e852f920871c0ac560d6),(14,uN2 14 0xe06a0e4a69b8612e39f15f35d851b34928a803e11e8b7fcd),(15,uN2 15 0x17a88e3a72468fc8c236dc1a5a6dc0b3876975bfa0d9a26d4b697),(16,uN2 16 0x2fde5283fe1aaa943cabd95e81da0fa31cb3ec8fd99cd60ebdfa6772e)]
def nc3_2_4 := [(17,uN2 17 0x72f97c317e9e549ac3c08b45b0524c3bfa1c05637ddc58ce10c120a73a7d4),(18,uN2 18 0x144cc2911469db81a92249612ccf73d8891ac459fba533ce4dc9b1f23889b01b8a),(19,uN2 19 0x281369361461474f0bcfa75e4858cea13e75286241f2ef16d1538be872d84987f49d7)]
def nc3_2_5 := [(20,uN2 20 0xff23c771a33be9297c7a2429d55dfc52153e63261ac3fb4d9d8f57f9f06266a2e7ec23abb2),(21,uN2 21 0x45f0025cbe060f71bca8305d5ee63fbe99133ab42d91102a62db00646940854e0dc9c0d61f8239e)]
def nc3_2_6 := [(22,uN2 22 0x15e7fac56b9726f36c7f49eaed7d99d322f043e4eb194fcfb5002ee4e74cb8617d0d38b4556d9eb4f228),(23,uN2 23 0x7cbd08f9e40aac117146bf30d3a892bd45c694f71c9997ab82fb3d71b08d25b8fd304edab7ca0d3a08bfaf2b)]
def nc3_2_7 := [(24,uN2 24 0x322d608cd9620ad5d3c7f05758d9d9babd6ad5e9246fcb020203cced1e54e4e6da19faed5f59341b4bcbfa4028b9b),(26,uN2 26 0xb816d64dff9e0c5776e41e6def10e90946d68cd203138509dc44b0b4d21df4a2f701129f6014d97368736711c92eb824899c99)]
def nc3_2_8 := [(29,uN2 29 0x2d69b3687bb15e6f650e4bf536ea8a7f989f8552815ec14bf772b7223d6d1621485f31008b33e29d92de1c3446d53e826072948c23c60fd2c57d1),(30,uN2 30 0x22d4fb39eb2388092754d8932ae1da4c5d4f4cc7074be25350c523f7fbc0d0d75c988463db3d9b7a4835d80bfb74f9a3c71610b4d8ef0eea89ee3f5963)]
def nc3_2_9 := [(35,uN2 35 0x247c7137b1323f6dcb72c62015c90a4669ff8f081016f0df6c4b8c3af42c17c4f894bf77b32b51c8bf181c2afe81dcfdfbd851648205fa457724b27b18d61b1723a51261c6649096306),(36,uN2 36 0x2f95832f9fca0614d2db1288113abec817f0e4297c7788db285dacfcd2883fae583115fbcbac4b8206e29af342b2f00fbf798f0624cadf5818cc4865b15f80e832aec2f4b0e99c437c355c52)]
def nc3_2_10 := [(42,uN2 42 0x494748bb19c4de7c46609396cbd0f588478c048403224bf626a7af8064bfd93b2a144adb48d04f716909eda1cc7d0188b031ab92d8b8dbeb70a3889b750a39b2a123a4468b769268ac65e43638ff1ec71e6664d026625b07c8c38f0)]
def smallNC3_2 := nc3_2_0 ++ nc3_2_1 ++ nc3_2_2 ++ nc3_2_3 ++ nc3_2_4 ++ nc3_2_5 ++ nc3_2_6 ++ nc3_2_7 ++ nc3_2_8 ++ nc3_2_9 ++ nc3_2_10
private def regC24_0_d : PLift (regC24_0.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_1_d : PLift (regC24_1.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_2_d : PLift (regC24_2.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_3_d : PLift (regC24_3.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_4_d : PLift (regC24_4.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_5_d : PLift (regC24_5.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_6_d : PLift (regC24_6.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_7_d : PLift (regC24_7.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_8_d : PLift (regC24_8.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_9_d : PLift (regC24_9.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_10_d : PLift (regC24_10.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def regC24_11_d : PLift (regC24_11.all checkRegCBaseBool = true) := ⟨by decide +kernel⟩
private def nc3_1_0_d : PLift (checkSmallNC3 1 nc3_1_0 = true) := ⟨by decide +kernel⟩
private def nc3_1_1_d : PLift (checkSmallNC3 1 nc3_1_1 = true) := ⟨by decide +kernel⟩
private def nc3_1_2_d : PLift (checkSmallNC3 1 nc3_1_2 = true) := ⟨by decide +kernel⟩
private def nc3_1_3_d : PLift (checkSmallNC3 1 nc3_1_3 = true) := ⟨by decide +kernel⟩
private def nc3_1_4_d : PLift (checkSmallNC3 1 nc3_1_4 = true) := ⟨by decide +kernel⟩
private def nc3_1_5_d : PLift (checkSmallNC3 1 nc3_1_5 = true) := ⟨by decide +kernel⟩
private def nc3_1_6_d : PLift (checkSmallNC3 1 nc3_1_6 = true) := ⟨by decide +kernel⟩
private def nc3_1_7_d : PLift (checkSmallNC3 1 nc3_1_7 = true) := ⟨by decide +kernel⟩
private def nc3_1_8_d : PLift (checkSmallNC3 1 nc3_1_8 = true) := ⟨by decide +kernel⟩
private def nc3_1_9_d : PLift (checkSmallNC3 1 nc3_1_9 = true) := ⟨by decide +kernel⟩
private def nc3_1_10_d : PLift (checkSmallNC3 1 nc3_1_10 = true) := ⟨by decide +kernel⟩
private def nc3_1_11_d : PLift (checkSmallNC3 1 nc3_1_11 = true) := ⟨by decide +kernel⟩
private def nc3_1_12_d : PLift (checkSmallNC3 1 nc3_1_12 = true) := ⟨by decide +kernel⟩
private def nc3_1_13_d : PLift (checkSmallNC3 1 nc3_1_13 = true) := ⟨by decide +kernel⟩
private def nc3_1_14_d : PLift (checkSmallNC3 1 nc3_1_14 = true) := ⟨by decide +kernel⟩
private def nc3_1_15_d : PLift (checkSmallNC3 1 nc3_1_15 = true) := ⟨by decide +kernel⟩
private def nc3_1_16_d : PLift (checkSmallNC3 1 nc3_1_16 = true) := ⟨by decide +kernel⟩
private def nc3_2_0_d : PLift (checkSmallNC3 2 nc3_2_0 = true) := ⟨by decide +kernel⟩
private def nc3_2_1_d : PLift (checkSmallNC3 2 nc3_2_1 = true) := ⟨by decide +kernel⟩
private def nc3_2_2_d : PLift (checkSmallNC3 2 nc3_2_2 = true) := ⟨by decide +kernel⟩
private def nc3_2_3_d : PLift (checkSmallNC3 2 nc3_2_3 = true) := ⟨by decide +kernel⟩
private def nc3_2_4_d : PLift (checkSmallNC3 2 nc3_2_4 = true) := ⟨by decide +kernel⟩
private def nc3_2_5_d : PLift (checkSmallNC3 2 nc3_2_5 = true) := ⟨by decide +kernel⟩
private def nc3_2_6_d : PLift (checkSmallNC3 2 nc3_2_6 = true) := ⟨by decide +kernel⟩
private def nc3_2_7_d : PLift (checkSmallNC3 2 nc3_2_7 = true) := ⟨by decide +kernel⟩
private def nc3_2_8_d : PLift (checkSmallNC3 2 nc3_2_8 = true) := ⟨by decide +kernel⟩
private def nc3_2_9_d : PLift (checkSmallNC3 2 nc3_2_9 = true) := ⟨by decide +kernel⟩
private def nc3_2_10_d : PLift (checkSmallNC3 2 nc3_2_10 = true) := ⟨by decide +kernel⟩
private def regC24Univ_d : PLift (checkRegC24Universal regC24Specs = true) := ⟨by decide +kernel⟩
private def regC24Exact_d : PLift (checkRegC24Exact regC24Specs = true) := ⟨by decide +kernel⟩
private def smallNC3_1_cov_d : PLift (checkNC3Cov 1 smallNC3_1 regC24Specs = true) := ⟨by decide +kernel⟩
private def smallNC3_2_cov_d : PLift (checkNC3Cov 2 smallNC3_2 regC24Specs = true) := ⟨by decide +kernel⟩
lemma regC24_0_ok : regC24_0.all checkRegCBaseBool = true := regC24_0_d.down
lemma regC24_1_ok : regC24_1.all checkRegCBaseBool = true := regC24_1_d.down
lemma regC24_2_ok : regC24_2.all checkRegCBaseBool = true := regC24_2_d.down
lemma regC24_3_ok : regC24_3.all checkRegCBaseBool = true := regC24_3_d.down
lemma regC24_4_ok : regC24_4.all checkRegCBaseBool = true := regC24_4_d.down
lemma regC24_5_ok : regC24_5.all checkRegCBaseBool = true := regC24_5_d.down
lemma regC24_6_ok : regC24_6.all checkRegCBaseBool = true := regC24_6_d.down
lemma regC24_7_ok : regC24_7.all checkRegCBaseBool = true := regC24_7_d.down
lemma regC24_8_ok : regC24_8.all checkRegCBaseBool = true := regC24_8_d.down
lemma regC24_9_ok : regC24_9.all checkRegCBaseBool = true := regC24_9_d.down
lemma regC24_10_ok : regC24_10.all checkRegCBaseBool = true := regC24_10_d.down
lemma regC24_11_ok : regC24_11.all checkRegCBaseBool = true := regC24_11_d.down
lemma regC24Specs_ok : regC24Specs.all checkRegCBaseBool = true := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (regC24_0_ok) (regC24_1_ok)) (regC24_2_ok)) (regC24_3_ok)) (regC24_4_ok)) (regC24_5_ok)) (regC24_6_ok)) (regC24_7_ok)) (regC24_8_ok)) (regC24_9_ok)) (regC24_10_ok)) (regC24_11_ok)
lemma nc3_1_0_ok : checkSmallNC3 1 nc3_1_0 = true := nc3_1_0_d.down
lemma nc3_1_1_ok : checkSmallNC3 1 nc3_1_1 = true := nc3_1_1_d.down
lemma nc3_1_2_ok : checkSmallNC3 1 nc3_1_2 = true := nc3_1_2_d.down
lemma nc3_1_3_ok : checkSmallNC3 1 nc3_1_3 = true := nc3_1_3_d.down
lemma nc3_1_4_ok : checkSmallNC3 1 nc3_1_4 = true := nc3_1_4_d.down
lemma nc3_1_5_ok : checkSmallNC3 1 nc3_1_5 = true := nc3_1_5_d.down
lemma nc3_1_6_ok : checkSmallNC3 1 nc3_1_6 = true := nc3_1_6_d.down
lemma nc3_1_7_ok : checkSmallNC3 1 nc3_1_7 = true := nc3_1_7_d.down
lemma nc3_1_8_ok : checkSmallNC3 1 nc3_1_8 = true := nc3_1_8_d.down
lemma nc3_1_9_ok : checkSmallNC3 1 nc3_1_9 = true := nc3_1_9_d.down
lemma nc3_1_10_ok : checkSmallNC3 1 nc3_1_10 = true := nc3_1_10_d.down
lemma nc3_1_11_ok : checkSmallNC3 1 nc3_1_11 = true := nc3_1_11_d.down
lemma nc3_1_12_ok : checkSmallNC3 1 nc3_1_12 = true := nc3_1_12_d.down
lemma nc3_1_13_ok : checkSmallNC3 1 nc3_1_13 = true := nc3_1_13_d.down
lemma nc3_1_14_ok : checkSmallNC3 1 nc3_1_14 = true := nc3_1_14_d.down
lemma nc3_1_15_ok : checkSmallNC3 1 nc3_1_15 = true := nc3_1_15_d.down
lemma nc3_1_16_ok : checkSmallNC3 1 nc3_1_16 = true := nc3_1_16_d.down
lemma smallNC3_1_ok : checkSmallNC3 1 smallNC3_1 = true := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (nc3_1_0_ok) (nc3_1_1_ok)) (nc3_1_2_ok)) (nc3_1_3_ok)) (nc3_1_4_ok)) (nc3_1_5_ok)) (nc3_1_6_ok)) (nc3_1_7_ok)) (nc3_1_8_ok)) (nc3_1_9_ok)) (nc3_1_10_ok)) (nc3_1_11_ok)) (nc3_1_12_ok)) (nc3_1_13_ok)) (nc3_1_14_ok)) (nc3_1_15_ok)) (nc3_1_16_ok)
lemma nc3_2_0_ok : checkSmallNC3 2 nc3_2_0 = true := nc3_2_0_d.down
lemma nc3_2_1_ok : checkSmallNC3 2 nc3_2_1 = true := nc3_2_1_d.down
lemma nc3_2_2_ok : checkSmallNC3 2 nc3_2_2 = true := nc3_2_2_d.down
lemma nc3_2_3_ok : checkSmallNC3 2 nc3_2_3 = true := nc3_2_3_d.down
lemma nc3_2_4_ok : checkSmallNC3 2 nc3_2_4 = true := nc3_2_4_d.down
lemma nc3_2_5_ok : checkSmallNC3 2 nc3_2_5 = true := nc3_2_5_d.down
lemma nc3_2_6_ok : checkSmallNC3 2 nc3_2_6 = true := nc3_2_6_d.down
lemma nc3_2_7_ok : checkSmallNC3 2 nc3_2_7 = true := nc3_2_7_d.down
lemma nc3_2_8_ok : checkSmallNC3 2 nc3_2_8 = true := nc3_2_8_d.down
lemma nc3_2_9_ok : checkSmallNC3 2 nc3_2_9 = true := nc3_2_9_d.down
lemma nc3_2_10_ok : checkSmallNC3 2 nc3_2_10 = true := nc3_2_10_d.down
lemma smallNC3_2_ok : checkSmallNC3 2 smallNC3_2 = true := all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (nc3_2_0_ok) (nc3_2_1_ok)) (nc3_2_2_ok)) (nc3_2_3_ok)) (nc3_2_4_ok)) (nc3_2_5_ok)) (nc3_2_6_ok)) (nc3_2_7_ok)) (nc3_2_8_ok)) (nc3_2_9_ok)) (nc3_2_10_ok)
lemma regC24Univ_ok : checkRegC24Universal regC24Specs = true := regC24Univ_d.down
lemma regC24Exact_ok : checkRegC24Exact regC24Specs = true := regC24Exact_d.down
lemma smallNC3_1_cov_ok : checkNC3Cov 1 smallNC3_1 regC24Specs = true := smallNC3_1_cov_d.down
lemma smallNC3_2_cov_ok : checkNC3Cov 2 smallNC3_2 regC24Specs = true := smallNC3_2_cov_d.down

lemma hasCycleGDL_nC3 (n : ℕ) (hn : 2 ≤ n) : HasCycleGDL (List.replicate n 3) := by
  simpa using hasCycleGDL_nC3_of_tables hbase_4 (Or.inl rfl) smallNC3_1_ok regC24Specs_ok regC24Univ_ok smallNC3_1_cov_ok (by simpa using hn)

lemma hasCycleGDL_c4_nC3 (n : ℕ) (hn : 1 ≤ n) : HasCycleGDL (4 :: List.replicate n 3) := by
  simpa using hasCycleGDL_nC3_of_tables hbase_4 (Or.inr rfl) smallNC3_2_ok regC24Specs_ok regC24Univ_ok smallNC3_2_cov_ok (by simpa using hn)

theorem main_proof : OMA.R_arxiv_1908_11300_R2.H1 := by
  intro c4 t3 odd5 hodd hbig hcase
  rw [← hasCycleGDL_iff_hasGDL]
  rcases hcase with hnil | hrc
  · subst hnil
    cases c4
    · simpa using hasCycleGDL_nC3 t3 (by simp at hbig; omega)
    · simpa using hasCycleGDL_c4_nC3 t3 (by simp at hbig; omega)
  · cases c4
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrc ⊢
      simpa [CoreGoal] using solve_of_regC_exact hbase_4 hasCycleGDL_nC3 hasCycleGDL_c4_nC3 regC24Specs_ok regC24Exact_ok (c := 1) (Or.inl rfl) hodd hrc
    · simp only [↓reduceIte] at hrc ⊢
      simpa [CoreGoal] using solve_of_regC_exact hbase_4 hasCycleGDL_nC3 hasCycleGDL_c4_nC3 regC24Specs_ok regC24Exact_ok (c := 2) (Or.inr rfl) hodd hrc

end HertzPicouleau

theorem OMA.solution : OMA.R_arxiv_1908_11300_R2.H1 := HertzPicouleau.main_proof

