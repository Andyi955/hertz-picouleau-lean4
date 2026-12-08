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
-- ============================================================================
-- COMPACT STAGE 3.5: Symbolic 1-Swap Engine (`~24 KiB`, down from 73.0 KiB!)
-- ============================================================================

def splitShiftValPiece (sp : SymPiece) (target : Aff3) (delta kmin : ℤ) : Option (List SymPiece) :=
  let rhs := aSub target sp.off
  let tgtPc : SymPiece := { lo := aC 0, hi := aC 1, sl := 0, off := target }
  let disjOk : Bool :=
    linGeBool sp.lo 0 kmin 0 1 0 0 1 0 &&
    linGeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0 &&
    checkPairSepBool sp tgtPc kmin 0 1 0 0 1 0
  if sp.sl == 0 then
    if rhs == aC 0 && linLeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0 &&
       linGeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0 then
      some [{ sp with off := aAdd target (aC delta) }]
    else if disjOk then some [sp] else none
  else if rhs.c0 % sp.sl == 0 && rhs.c1 % sp.sl == 0 && rhs.c2 % sp.sl == 0 then
    let js : Aff3 := ⟨rhs.c0 / sp.sl, rhs.c1 / sp.sl, rhs.c2 / sp.sl⟩
    if linGeBool (aSub js sp.lo) 0 kmin 0 1 0 0 1 0 &&
       linGeBool (aSub sp.hi js) 1 kmin 0 1 0 0 1 0 then
      let pre := if js == sp.lo then [] else [{ sp with hi := js }]
      let mid := [{ lo := js, hi := aAdd js (aC 1), sl := 0, off := aAdd target (aC delta) }]
      let post := if aAdd js (aC 1) == sp.hi then [] else [{ sp with lo := aAdd js (aC 1) }]
      some (pre ++ mid ++ post)
    else if disjOk then some [sp] else none
  else if disjOk then some [sp] else none

def splitShiftValList (pcs : List SymPiece) (target : Aff3) (delta kmin : ℤ) : Option (List SymPiece) :=
  flatMapOpt (fun sp => splitShiftValPiece sp target delta kmin) pcs

lemma splitShiftValPiece_exact {sp : SymPiece} {target : Aff3} {delta kmin k : ℤ} {out : List SymPiece}
    (hk : kmin ≤ k) (hok : splitShiftValPiece sp target delta kmin = some out) :
    ∀ j : ℕ, 0 ≤ sp.lo.eval k 0 → (sp.lo.eval k 0).toNat ≤ j → j < (sp.hi.eval k 0).toNat →
      ∃ q ∈ out, 0 ≤ q.lo.eval k 0 ∧ (q.lo.eval k 0).toNat ≤ j ∧ j < (q.hi.eval k 0).toNat ∧
        q.sl * (j : ℤ) + q.off.eval k 0 =
          if sp.sl * (j : ℤ) + sp.off.eval k 0 = target.eval k 0 then target.eval k 0 + delta
          else sp.sl * (j : ℤ) + sp.off.eval k 0 := by
  have hq : (0 : ℤ) < 1 := by omega
  have hlo : (0 : ℤ) * k + 0 ≤ 1 * 0 := by omega
  have hhi : (1 : ℤ) * 0 ≤ 0 * k + 0 := by omega
  let tgtPc : SymPiece := { lo := aC 0, hi := aC 1, sl := 0, off := target }
  have hdisj : (linGeBool sp.lo 0 kmin 0 1 0 0 1 0 &&
      linGeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0 &&
      checkPairSepBool sp tgtPc kmin 0 1 0 0 1 0) = true →
      ∀ j : ℕ, (sp.lo.eval k 0).toNat ≤ j → j < (sp.hi.eval k 0).toNat →
        sp.sl * (j : ℤ) + sp.off.eval k 0 ≠ target.eval k 0 := by
    intro hd j hj1 hj2 heq; simp only [Bool.and_eq_true] at hd
    have h1 := linGeBool_sound hq hq hk hlo hhi hd.1.1
    have h2 := linGeBool_sound hq hq hk hlo hhi hd.1.2; rw [Aff3.eval_aSub] at h2
    have hsep := checkPairSepBool_sound hq hq hk hlo hhi h1 (by omega)
      (by simp [tgtPc, Aff3.eval_aC]) (by simp [tgtPc, Aff3.eval_aC]) hd.2
    have hnorm := SymPiece.normSingleton_eval (sp := sp) (k := k) (m := 0) h1 (by omega) hj1 hj2
    have htn := SymPiece.normSingleton_eval (sp := tgtPc) (k := k) (m := 0) (j := 0)
      (by simp [tgtPc, Aff3.eval_aC]) (by simp [tgtPc, Aff3.eval_aC]) (by simp [tgtPc, Aff3.eval_aC]) (by simp [tgtPc, Aff3.eval_aC])
    exact APPiece.disjoint_of_separated hsep (d := target.eval k 0)
      ⟨j, by simp [SymPiece.toAP, hnorm.2.1, hj1], by simp [SymPiece.toAP, hnorm.2.2, hj2], by simp only [SymPiece.toAP]; rw [← hnorm.1]; exact heq.symm⟩
      ⟨0, by simp [SymPiece.toAP, htn.2.1, tgtPc, Aff3.eval_aC], by simp [SymPiece.toAP, htn.2.2, tgtPc, Aff3.eval_aC], by simp only [SymPiece.toAP]; rw [← htn.1]; simp [tgtPc]⟩
  have hdisj_br : ∀ {b : Bool}, b = (linGeBool sp.lo 0 kmin 0 1 0 0 1 0 &&
      linGeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0 && checkPairSepBool sp tgtPc kmin 0 1 0 0 1 0) →
      (if b then some [sp] else none) = some out →
      ∀ j, 0 ≤ sp.lo.eval k 0 → (sp.lo.eval k 0).toNat ≤ j → j < (sp.hi.eval k 0).toNat →
        ∃ q ∈ out, 0 ≤ q.lo.eval k 0 ∧ (q.lo.eval k 0).toNat ≤ j ∧ j < (q.hi.eval k 0).toNat ∧
          q.sl * (j : ℤ) + q.off.eval k 0 = if sp.sl * (j : ℤ) + sp.off.eval k 0 = target.eval k 0 then target.eval k 0 + delta else sp.sl * (j : ℤ) + sp.off.eval k 0 := by
    intro b hb he j h0 hj1 hj2; cases b with
    | false => simp at he
    | true => simp at he; subst he; exact ⟨sp, by simp, h0, hj1, hj2, by rw [if_neg (hdisj hb.symm j hj1 hj2)]⟩
  dsimp only [splitShiftValPiece] at hok
  by_cases hsl0 : sp.sl == 0
  · rw [if_pos hsl0] at hok; have hsl : sp.sl = 0 := beq_iff_eq.mp hsl0
    by_cases hcond : (aSub target sp.off == aC 0 && linLeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0 &&
        linGeBool (aSub sp.hi sp.lo) 1 kmin 0 1 0 0 1 0) = true
    · rw [if_pos hcond] at hok; cases hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have heq0 := congrArg (fun a => a.eval k 0) hcond.1.1; rw [Aff3.eval_aSub, Aff3.eval_aC] at heq0
      intro j h0 hj1 hj2
      exact ⟨{ sp with off := aAdd target (aC delta) }, by simp, h0, hj1, hj2, by dsimp only; rw [hsl, if_pos (by omega), Aff3.eval_aAdd, Aff3.eval_aC]; omega⟩
    · rw [if_neg hcond] at hok; exact hdisj_br rfl hok
  · rw [if_neg hsl0] at hok; have hsl : sp.sl ≠ 0 := fun h => hsl0 (beq_iff_eq.mpr h)
    let rhs := aSub target sp.off
    by_cases hdiv : (rhs.c0 % sp.sl == 0 && rhs.c1 % sp.sl == 0 && rhs.c2 % sp.sl == 0) = true
    · rw [if_pos hdiv] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
      let js : Aff3 := ⟨rhs.c0 / sp.sl, rhs.c1 / sp.sl, rhs.c2 / sp.sl⟩
      have hjs_mul : sp.sl * js.eval k 0 = target.eval k 0 - sp.off.eval k 0 := by
        have h0 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv.1.1)
        have h1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv.1.2)
        have h2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv.2)
        rw [← Aff3.eval_aSub target sp.off k 0]; simp only [js, Aff3.eval]
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, h0, h1, h2]
      by_cases hin : (linGeBool (aSub js sp.lo) 0 kmin 0 1 0 0 1 0 &&
          linGeBool (aSub sp.hi js) 1 kmin 0 1 0 0 1 0) = true
      · rw [if_pos hin] at hok; cases hok; simp only [Bool.and_eq_true] at hin
        have hlo_js := linGeBool_sound hq hq hk hlo hhi hin.1; rw [Aff3.eval_aSub] at hlo_js
        have hhi_js := linGeBool_sound hq hq hk hlo hhi hin.2; rw [Aff3.eval_aSub] at hhi_js
        intro j h0 hj1 hj2; have hjs0 : 0 ≤ js.eval k 0 := by omega
        by_cases hje : (j : ℤ) = js.eval k 0
        · refine ⟨{ lo := js, hi := aAdd js (aC 1), sl := 0, off := aAdd target (aC delta) }, by dsimp only [js, rhs]; simp,
            hjs0, by dsimp only; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, ?_⟩
          dsimp only; rw [hje, if_pos (by linarith [hjs_mul]), Aff3.eval_aAdd, Aff3.eval_aC]; omega
        · have hne : sp.sl * (j : ℤ) + sp.off.eval k 0 ≠ target.eval k 0 := fun heq => hje (by
            have : sp.sl * ((j : ℤ) - js.eval k 0) = 0 := by linarith
            rcases Int.mul_eq_zero.mp this with h0' | h0'; exact absurd h0' hsl; omega)
          rw [if_neg hne]
          by_cases hlt : (j : ℤ) < js.eval k 0
          · have hne' : (js == sp.lo) = false := by cases hq' : (js == sp.lo); rfl; have := congrArg (fun a => a.eval k 0) (beq_iff_eq.mp hq'); omega
            exact ⟨{ sp with hi := js }, by dsimp only [js, rhs] at hne' ⊢; simp [hne'], h0, hj1, by dsimp only; omega, rfl⟩
          · have hne' : (aAdd js (aC 1) == sp.hi) = false := by cases hq' : (aAdd js (aC 1) == sp.hi); rfl; have := congrArg (fun a => a.eval k 0) (beq_iff_eq.mp hq'); rw [Aff3.eval_aAdd, Aff3.eval_aC] at this; omega
            exact ⟨{ sp with lo := aAdd js (aC 1) }, by dsimp only [js, rhs] at hne' ⊢; simp [hne'],
              by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, hj2, rfl⟩
      · rw [if_neg hin] at hok; exact hdisj_br rfl hok
    · rw [if_neg hdiv] at hok; exact hdisj_br rfl hok

lemma splitShiftValList_cov {pcs out : List SymPiece} {target : Aff3} {delta kmin k : ℤ}
    {p : ℕ} {orig : ℕ → ℤ} (hk : kmin ≤ k) (hcov : SymCov pcs k 0 p orig)
    (hok : splitShiftValList pcs target delta kmin = some out) :
    SymCov out k 0 p (fun j => if orig j = target.eval k 0 then target.eval k 0 + delta else orig j) := fun j hj => by
  rcases hcov j hj with ⟨sp, hsp, h0, hlo, hhi, heq⟩
  rcases flatMapOpt_mem hok hsp with ⟨xs, hxs, hsub⟩
  rcases splitShiftValPiece_exact hk hxs j h0 hlo hhi with ⟨q, hqm, hq0, hqlo, hqhi, hqeq⟩
  exact ⟨q, hsub q hqm, hq0, hqlo, hqhi, by dsimp only; rw [heq, hqeq]⟩

structure BandSpec1Swap where
  g1_0 : Fin 6
  g1_1 : Fin 6
  g1_2 : Fin 6
  g2_0 : Fin 6
  g2_1 : Fin 6
  g2_2 : Fin 6
  m1_0 : Fin 3
  m1_1 : Fin 3
  m1_2 : Fin 3
  m2_0 : Fin 3
  m2_1 : Fin 3
  m2_2 : Fin 3
  hs : ℕ
  swRight : Bool
  r1 : ℤ
  step1 : ℤ
  r2 : ℤ
  step2 : ℤ
  r1_6 : ℕ
  r1_12 : ℕ
  r2_6 : ℕ
  r2_12 : ℕ
  s1 : Fin 4
  s2 : Fin 4
  m1e : Bool
  kmin : ℤ

def BandSpec1Swap.p1Aff (sp : BandSpec1Swap) : Aff3 := ⟨sp.r1, sp.step1, 0⟩
def BandSpec1Swap.p2Aff (sp : BandSpec1Swap) : Aff3 := ⟨sp.r2, sp.step2, 0⟩
def BandSpec1Swap.slotSizeAff (sp : BandSpec1Swap) (bi : ℕ) : Aff3 :=
  if bi == sp.g1_0.1 || bi == sp.g1_1.1 || bi == sp.g1_2.1 then sp.p1Aff else sp.p2Aff
def BandSpec1Swap.slotStartAff (sp : BandSpec1Swap) : ℕ → Aff3
  | 0 => let b := aAdd sp.p1Aff sp.p2Aff; if sp.hs == 0 then aAdd b (aC 3) else b
  | n + 1 => let prev := aAdd (sp.slotStartAff n) (sp.slotSizeAff n); if sp.hs == n + 1 then aAdd prev (aC 3) else prev
def BandSpec1Swap.LHAff (sp : BandSpec1Swap) : Aff3 :=
  if sp.hs == 0 then aAdd sp.p1Aff sp.p2Aff else aAdd (sp.slotStartAff (sp.hs - 1)) (sp.slotSizeAff (sp.hs - 1))
def BandSpec1Swap.swapSlot (sp : BandSpec1Swap) : ℕ := if sp.swRight then sp.hs else sp.hs - 1
def BandSpec1Swap.swapTargetAff (sp : BandSpec1Swap) : Aff3 :=
  if sp.swRight then aAdd sp.LHAff (aC 3) else aSub sp.LHAff (aC 1)
def BandSpec1Swap.swapDelta (sp : BandSpec1Swap) : ℤ := if sp.swRight then -1 else 1
def BandSpec1Swap.slotList (sp : BandSpec1Swap) : List ℕ :=
  [sp.g1_0.1, sp.g1_1.1, sp.g1_2.1, sp.g2_0.1, sp.g2_1.1, sp.g2_2.1]

def BandSpec1Swap.buildBand (sp : BandSpec1Swap) (bi : Fin 6) (md : Fin 3)
    (pA : Aff3) (r6 r12 : ℕ) (s : Fin 4) : Option (List SymPiece) := do
  let Mm1 := aSub (aAdd (aSc 5 (aAdd sp.p1Aff sp.p2Aff)) (aC 3)) (aC 1)
  let raw ← symBandAff (bi.1 == 5) sp.m1e md pA r6 r12 s (sp.slotStartAff bi.1) Mm1 sp.kmin 0 1 0 0 1 0
  if bi.1 == sp.swapSlot then splitShiftValList raw sp.swapTargetAff sp.swapDelta sp.kmin else some raw

def BandSpec1Swap.buildTaggedPcs (sp : BandSpec1Swap) : Option (List (Fin 13 × SymPiece)) := do
  let p1A := sp.p1Aff; let p2A := sp.p2Aff
  let Mm2 := aSub (aAdd (aSc 5 (aAdd p1A p2A)) (aC 3)) (aC 2)
  let x1 ← sp.buildBand sp.g1_0 sp.m1_0 p1A sp.r1_6 sp.r1_12 sp.s1
  let y1 ← sp.buildBand sp.g1_1 sp.m1_1 p1A sp.r1_6 sp.r1_12 sp.s1
  let z1 ← sp.buildBand sp.g1_2 sp.m1_2 p1A sp.r1_6 sp.r1_12 sp.s1
  let x2 ← sp.buildBand sp.g2_0 sp.m2_0 p2A sp.r2_6 sp.r2_12 sp.s2
  let y2 ← sp.buildBand sp.g2_1 sp.m2_1 p2A sp.r2_6 sp.r2_12 sp.s2
  let z2 ← sp.buildBand sp.g2_2 sp.m2_2 p2A sp.r2_6 sp.r2_12 sp.s2
  let sub := fun a b => subAff a b sp.kmin 0 1 0 0 1 0
  let d1 ← sub x1 [{ lo := aC 0, hi := p1A, sl := -1, off := Mm2 }]
  let d2 ← sub y1 x1; let d3 ← sub z1 y1
  let d4 ← sub [{ lo := aC 0, hi := p1A, sl := 1, off := aC 0 }] z1
  let d6 ← sub x2 [{ lo := aC 0, hi := p2A, sl := -1, off := aSub Mm2 p1A }]
  let d7 ← sub y2 x2; let d8 ← sub z2 y2
  let d9 ← sub [{ lo := aC 0, hi := p2A, sl := 1, off := p1A }] z2
  let c3 : List (Fin 13 × SymPiece) :=
    if sp.swRight then [(10, ⟨aC 0, aC 1, 0, aC 3⟩), (11, ⟨aC 0, aC 1, 0, aC (-2)⟩), (12, ⟨aC 0, aC 1, 0, aC (-1)⟩)]
    else [(10, ⟨aC 0, aC 1, 0, aC (-3)⟩), (11, ⟨aC 0, aC 1, 0, aC 2⟩), (12, ⟨aC 0, aC 1, 0, aC 1⟩)]
  some ([(0, ⟨aC 0, p1A, -2, Mm2⟩)] ++ d1.map (1, ·) ++ d2.map (2, ·) ++ d3.map (3, ·) ++ d4.map (4, ·) ++
        [(5, ⟨aC 0, p2A, -2, aSub Mm2 (aSc 2 p1A)⟩)] ++ d6.map (6, ·) ++ d7.map (7, ·) ++ d8.map (8, ·) ++ d9.map (9, ·) ++ c3)

def checkBandSpec1Swap (sp : BandSpec1Swap) : Bool :=
  let p1A := sp.p1Aff; let p2A := sp.p2Aff; let bA := aAdd p1A p2A; let MA := aAdd (aSc 5 bA) (aC 3)
  [0, 1, 2, 3, 4, 5].all (fun i => sp.slotList.contains i) && decide sp.slotList.Nodup &&
  decide (1 ≤ sp.hs) && decide (sp.hs ≤ 4) &&
  linGeBool p1A 6 sp.kmin 0 1 0 0 1 0 && decide (sp.step1 % 6 = 0) && decide ((sp.r1 % 6).toNat = sp.r1_6) &&
  decide (sp.r1_6 ≠ 2) && decide (sp.r1_6 ≠ 3) &&
  linGeBool p2A 6 sp.kmin 0 1 0 0 1 0 && decide (sp.step2 % 6 = 0) && decide ((sp.r2 % 6).toNat = sp.r2_6) &&
  decide (sp.r2_6 ≠ 2) && decide (sp.r2_6 ≠ 3) &&
  (aSub (aAdd (sp.slotStartAff 5) (sp.slotSizeAff 5)) (aC 1) == aSub (aSub MA (aC 1)) bA) &&
  match sp.buildTaggedPcs with | none => false | some tpcs => checkTrapezoidBool (tpcs.map Prod.snd) (aC 1) sp.kmin 0 1 0 0 1 0

private def isC3Aux (swRight : Bool) (L_H v : ℕ) : Prop :=
  (swRight = true ∧ (v = L_H ∨ v = L_H + 1 ∨ v = L_H + 3)) ∨
  (swRight = false ∧ (v = L_H - 1 ∨ v = L_H + 1 ∨ v = L_H + 2))

private noncomputable def regSlotAux (b M L_H swSlot swNew : ℕ) (swRight : Bool) (st sz : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < b then 0
  else if M - 1 - b ≤ v ∧ v < M - 1 then 1
  else if isC3Aux swRight L_H v then 2
  else if v = M - 1 then 8
  else if v = swNew then 3 + swSlot
  else if st 0 ≤ v ∧ v < st 0 + sz 0 then 3
  else if st 1 ≤ v ∧ v < st 1 + sz 1 then 4
  else if st 2 ≤ v ∧ v < st 2 + sz 2 then 5
  else if st 3 ≤ v ∧ v < st 3 + sz 3 then 6
  else if st 4 ≤ v ∧ v < st 4 + sz 4 then 7
  else 8

private lemma regSlotAux_band {b M L_H swSlot swNew : ℕ} {swRight : Bool} {st sz : ℕ → ℕ}
    (hmono : ∀ i j, i < j → st i + sz i ≤ st j)
    {bi : Fin 6} {w : ℕ} (h1 : st bi.1 ≤ w) (h2 : w < st bi.1 + sz bi.1)
    (hb : ¬ w < b) (hhi : ¬ (M - 1 - b ≤ w ∧ w < M - 1))
    (hc3 : ¬ isC3Aux swRight L_H w) (hm1 : w ≠ M - 1) (hsw : w ≠ swNew) :
    regSlotAux b M L_H swSlot swNew swRight st sz w = 3 + bi.1 := by
  dsimp only [regSlotAux]
  rw [if_neg hb, if_neg hhi, if_neg hc3, if_neg hm1, if_neg hsw]
  fin_cases bi <;> dsimp only at h1 h2 ⊢
  · rw [if_pos ⟨h1, h2⟩]
  · rw [if_neg (by have := hmono 0 1 (by omega); omega), if_pos ⟨h1, h2⟩]
  · rw [if_neg (by have := hmono 0 2 (by omega); omega), if_neg (by have := hmono 1 2 (by omega); omega), if_pos ⟨h1, h2⟩]
  · rw [if_neg (by have := hmono 0 3 (by omega); omega), if_neg (by have := hmono 1 3 (by omega); omega), if_neg (by have := hmono 2 3 (by omega); omega), if_pos ⟨h1, h2⟩]
  · rw [if_neg (by have := hmono 0 4 (by omega); omega), if_neg (by have := hmono 1 4 (by omega); omega), if_neg (by have := hmono 2 4 (by omega); omega), if_neg (by have := hmono 3 4 (by omega); omega), if_pos ⟨h1, h2⟩]
  · rw [if_neg (by have := hmono 0 5 (by omega); omega), if_neg (by have := hmono 1 5 (by omega); omega), if_neg (by have := hmono 2 5 (by omega); omega), if_neg (by have := hmono 3 5 (by omega); omega), if_neg (by have := hmono 4 5 (by omega); omega)]

private lemma evalBand_props_aux {b M L_H swSlot swOld swNew : ℕ} {swRight m1e : Bool} {st sz : ℕ → ℕ}
    (hst_mono : ∀ i j, i < j → st i + sz i ≤ st j)
    (hst_b : ∀ bi, b ≤ st bi)
    (hsz_ge6 : ∀ bi, 6 ≤ sz bi)
    (hend_eq : st 5 + sz 5 - 1 = M - 1 - b)
    (hLH_rng : b + 6 ≤ L_H ∧ L_H + 3 + 6 ≤ M - 1 - b)
    (hsw_rng : b ≤ swNew ∧ swNew < M - 1 - b ∧ L_H ≤ swNew ∧ swNew < L_H + 3 ∧
      (swRight = true → swOld = L_H + 3) ∧ (swRight = false → swOld = L_H - 1) ∧
      ¬ isC3Aux swRight L_H swNew)
    (hslot_bnd : ∀ (bi : Fin 6) w, st bi.1 ≤ w → w < st bi.1 + sz bi.1 - (if bi.1 = 5 then 1 else 0) →
      ((bi.1 = swSlot → w ≠ swOld) → ¬ isC3Aux swRight L_H w) ∧ w ≠ swNew)
    (bi : Fin 6) (md : Fin 3) (p : ℕ) (s : Fin 4)
    (hszp : sz bi.1 = p) (hp2' : p % 6 = 2 → 8 ≤ p) (hp3' : p % 6 = 3 → 9 ≤ p) :
    let ev := fun j => let orig := bandVal p (st bi.1) (M - 1) (bi.1 == 5) m1e md s j
      if bi.1 = swSlot ∧ orig = swOld then swNew else orig
    (∀ j < p, ev j < M ∧ regSlotAux b M L_H swSlot swNew swRight st sz (ev j) = 3 + bi.1) ∧
    (∀ j1 < p, ∀ j2 < p, ev j1 = ev j2 → j1 = j2) := by
  intro ev
  have hhi_b : st bi.1 + p - (if bi.1 = 5 then 1 else 0) ≤ M - 1 - b := by
    by_cases h5 : bi.1 = 5
    · rw [if_pos h5, h5]; rw [h5] at hszp; rw [← hszp, hend_eq]
    · rw [if_neg h5]; have hm := hst_mono bi.1 5 (by omega); have h6 := hsz_ge6 5
      rw [← hszp]; exact Nat.le_trans (m := st 5 + sz 5 - 1) (by omega) (Nat.le_of_eq hend_eq)
  constructor
  · intro j hj
    have hbm := bandVal_mem (L := st bi.1) (Mm1 := M - 1) (isLast := (bi.1 == 5)) (m1End := m1e) (md := md) (s := s) hp2' hp3' hj
    dsimp only [ev]
    by_cases hsw : bi.1 = swSlot ∧ bandVal p (st bi.1) (M - 1) (bi.1 == 5) m1e md s j = swOld
    · rw [if_pos hsw]; refine ⟨by omega, ?_⟩
      dsimp only [regSlotAux]
      rw [if_neg (by omega), if_neg (by omega), if_neg hsw_rng.2.2.2.2.2.2, if_neg (by omega), if_pos rfl, hsw.1]
    · rw [if_neg hsw]
      rcases hbm with ⟨hf, h1, h2⟩ | ⟨ht, ⟨h1, h2⟩ | hm1⟩
      · have hne5 : bi.1 ≠ 5 := fun h => by simp [h] at hf
        have h2' : bandVal p (st bi.1) (M - 1) (bi.1 == 5) m1e md s j < st bi.1 + sz bi.1 - (if bi.1 = 5 then 1 else 0) := by rw [if_neg hne5]; omega
        have ⟨hnc, hnsw⟩ := hslot_bnd bi _ h1 h2'
        refine ⟨by omega, regSlotAux_band hst_mono h1 (by omega) (by have := hst_b bi.1; omega) (by omega)
          (hnc (fun he hwo => hsw ⟨he, hwo⟩)) (by omega) hnsw⟩
      · have he5 : bi.1 = 5 := beq_iff_eq.mp ht
        have h2' : bandVal p (st bi.1) (M - 1) (bi.1 == 5) m1e md s j < st bi.1 + sz bi.1 - (if bi.1 = 5 then 1 else 0) := by rw [if_pos he5]; omega
        have ⟨hnc, hnsw⟩ := hslot_bnd bi _ h1 h2'
        refine ⟨by omega, regSlotAux_band hst_mono h1 (by omega) (by have := hst_b bi.1; omega) (by omega)
          (hnc (fun he hwo => hsw ⟨he, hwo⟩)) (by omega) hnsw⟩
      · have he5 : bi.1 = 5 := beq_iff_eq.mp ht
        refine ⟨by omega, ?_⟩; dsimp only [regSlotAux]; rw [hm1]
        have hnc : ¬ isC3Aux swRight L_H (M - 1) := by dsimp only [isC3Aux]; cases swRight <;> simp <;> omega
        rw [if_neg (by omega), if_neg (by omega), if_neg hnc, if_pos rfl]; omega
  · intro j1 h1 j2 h2 heq
    have hMm1 : st bi.1 + p - 1 ≤ M - 1 := by
      by_cases h5 : bi.1 = 5
      · rw [h5] at hszp ⊢; omega
      · have := hst_mono bi.1 5 (by omega); have := hsz_ge6 5; omega
    have hne_sw : ∀ j < p, bandVal p (st bi.1) (M - 1) (bi.1 == 5) m1e md s j ≠ swNew := fun j hj => by
      rcases bandVal_mem (L := st bi.1) (Mm1 := M - 1) (isLast := (bi.1 == 5)) (m1End := m1e) (md := md) (s := s) hp2' hp3' hj with ⟨hf, h1', h2'⟩ | ⟨ht, ⟨h1', h2'⟩ | hm1⟩
      · exact (hslot_bnd bi _ h1' (by rw [if_neg (fun h => by simp [h] at hf)]; omega)).2
      · exact (hslot_bnd bi _ h1' (by rw [if_pos (beq_iff_eq.mp ht)]; omega)).2
      · rw [hm1]; omega
    dsimp only [ev] at heq; split_ifs at heq with ha hb
    · exact bandVal_inj hp2' hp3' hMm1 h1 h2 (ha.2.trans hb.2.symm)
    · exact absurd heq.symm (hne_sw j2 h2)
    · exact absurd heq (hne_sw j1 h1)
    · exact bandVal_inj hp2' hp3' hMm1 h1 h2 heq

private lemma tag1Swap_inj {p1 p2 M g10 g11 g12 g20 g21 g22 : ℕ}
    (hnd : g10 ≠ g11 ∧ g10 ≠ g12 ∧ g10 ≠ g20 ∧ g10 ≠ g21 ∧ g10 ≠ g22 ∧
           g11 ≠ g12 ∧ g11 ≠ g20 ∧ g11 ≠ g21 ∧ g11 ≠ g22 ∧
           g12 ≠ g20 ∧ g12 ≠ g21 ∧ g12 ≠ g22 ∧
           g20 ≠ g21 ∧ g20 ≠ g22 ∧ g21 ≠ g22)
    {x1 y1 z1 x2 y2 z2 : ℕ → ℕ}
    (hx1 : ∀ j1 < p1, ∀ j2 < p1, x1 j1 = x1 j2 → j1 = j2)
    (hy1 : ∀ j1 < p1, ∀ j2 < p1, y1 j1 = y1 j2 → j1 = j2)
    (hz1 : ∀ j1 < p1, ∀ j2 < p1, z1 j1 = z1 j2 → j1 = j2)
    (hx2 : ∀ j1 < p2, ∀ j2 < p2, x2 j1 = x2 j2 → j1 = j2)
    (hy2 : ∀ j1 < p2, ∀ j2 < p2, y2 j1 = y2 j2 → j1 = j2)
    (hz2 : ∀ j1 < p2, ∀ j2 < p2, z2 j1 = z2 j2 → j1 = j2)
    {i1 i2 q1 q2 : ℕ} (hi1 : i1 < p1 + p2) (hi2 : i2 < p1 + p2) (hq1 : q1 < 5) (hq2 : q2 < 5)
    (hM : p1 + p2 < M - 1)
    (htag : (if q1 = 0 then 0 else if q1 = 1 then 1 else if i1 < p1 then (if q1 = 2 then 3 + g10 else if q1 = 3 then 3 + g11 else 3 + g12) else (if q1 = 2 then 3 + g20 else if q1 = 3 then 3 + g21 else 3 + g22)) =
            (if q2 = 0 then 0 else if q2 = 1 then 1 else if i2 < p1 then (if q2 = 2 then 3 + g10 else if q2 = 3 then 3 + g11 else 3 + g12) else (if q2 = 2 then 3 + g20 else if q2 = 3 then 3 + g21 else 3 + g22)))
    (heq : (if q1 = 0 then i1 else if q1 = 1 then M - 2 - i1 else if i1 < p1 then (if q1 = 2 then x1 i1 else if q1 = 3 then y1 i1 else z1 i1) else (if q1 = 2 then x2 (i1 - p1) else if q1 = 3 then y2 (i1 - p1) else z2 (i1 - p1))) =
           (if q2 = 0 then i2 else if q2 = 1 then M - 2 - i2 else if i2 < p1 then (if q2 = 2 then x1 i2 else if q2 = 3 then y1 i2 else z1 i2) else (if q2 = 2 then x2 (i2 - p1) else if q2 = 3 then y2 (i2 - p1) else z2 (i2 - p1)))) :
    i1 = i2 ∧ q1 = q2 := by
  have hdet : ∀ i q, i < p1 + p2 → q < 5 →
      let t := if q = 0 then 0 else if q = 1 then 1 else if i < p1 then (if q = 2 then 3 + g10 else if q = 3 then 3 + g11 else 3 + g12) else (if q = 2 then 3 + g20 else if q = 3 then 3 + g21 else 3 + g22)
      let v := if q = 0 then i else if q = 1 then M - 2 - i else if i < p1 then (if q = 2 then x1 i else if q = 3 then y1 i else z1 i) else (if q = 2 then x2 (i - p1) else if q = 3 then y2 (i - p1) else z2 (i - p1))
      (t = 0 → q = 0 ∧ v = i) ∧ (t = 1 → q = 1 ∧ v = M - 2 - i) ∧
      (t = 3 + g10 → i < p1 ∧ q = 2 ∧ v = x1 i) ∧ (t = 3 + g11 → i < p1 ∧ q = 3 ∧ v = y1 i) ∧
      (t = 3 + g12 → i < p1 ∧ q = 4 ∧ v = z1 i) ∧ (t = 3 + g20 → ¬ i < p1 ∧ q = 2 ∧ v = x2 (i - p1)) ∧
      (t = 3 + g21 → ¬ i < p1 ∧ q = 3 ∧ v = y2 (i - p1)) ∧ (t = 3 + g22 → ¬ i < p1 ∧ q = 4 ∧ v = z2 (i - p1)) := fun i q hi hq => by
    rcases hnd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
    intro t v
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · have ht : t = 0 := by dsimp only [t]; rw [if_pos rfl]
      have hv : v = i := by dsimp only [v]; rw [if_pos rfl]
      rw [ht, hv]
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega))⟩
    · have ht : t = 1 := by dsimp only [t]; rw [if_neg (by decide), if_pos rfl]
      have hv : v = M - 2 - i := by dsimp only [v]; rw [if_neg (by decide), if_pos rfl]
      rw [ht, hv]
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega)), fun h => absurd h (Nat.ne_of_lt (by omega))⟩
    · by_cases hlt : i < p1
      · have ht : t = 3 + g10 := by dsimp only [t]; rw [if_neg (by decide), if_neg (by decide), if_pos hlt, if_pos rfl]
        have hv : v = x1 i := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_pos hlt, if_pos rfl]
        rw [ht, hv]
        exact ⟨fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd h (Nat.ne_of_gt (by omega)), fun _ => ⟨hlt, rfl, rfl⟩, fun h => absurd (Nat.add_left_cancel h) h01, fun h => absurd (Nat.add_left_cancel h) h02, fun h => absurd (Nat.add_left_cancel h) h03, fun h => absurd (Nat.add_left_cancel h) h04, fun h => absurd (Nat.add_left_cancel h) h05⟩
      · have ht : t = 3 + g20 := by dsimp only [t]; rw [if_neg (by decide), if_neg (by decide), if_neg hlt, if_pos rfl]
        have hv : v = x2 (i - p1) := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_neg hlt, if_pos rfl]
        rw [ht, hv]
        exact ⟨fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd (Nat.add_left_cancel h).symm h03, fun h => absurd (Nat.add_left_cancel h).symm h13, fun h => absurd (Nat.add_left_cancel h).symm h23, fun _ => ⟨hlt, rfl, rfl⟩, fun h => absurd (Nat.add_left_cancel h) h34, fun h => absurd (Nat.add_left_cancel h) h35⟩
    · by_cases hlt : i < p1
      · have ht : t = 3 + g11 := by dsimp only [t]; rw [if_neg (by decide), if_neg (by decide), if_pos hlt, if_neg (by decide), if_pos rfl]
        have hv : v = y1 i := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_pos hlt, if_neg (by decide), if_pos rfl]
        rw [ht, hv]
        exact ⟨fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd (Nat.add_left_cancel h).symm h01, fun _ => ⟨hlt, rfl, rfl⟩, fun h => absurd (Nat.add_left_cancel h) h12, fun h => absurd (Nat.add_left_cancel h) h13, fun h => absurd (Nat.add_left_cancel h) h14, fun h => absurd (Nat.add_left_cancel h) h15⟩
      · have ht : t = 3 + g21 := by dsimp only [t]; rw [if_neg (by decide), if_neg (by decide), if_neg hlt, if_neg (by decide), if_pos rfl]
        have hv : v = y2 (i - p1) := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_neg hlt, if_neg (by decide), if_pos rfl]
        rw [ht, hv]
        exact ⟨fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd (Nat.add_left_cancel h).symm h04, fun h => absurd (Nat.add_left_cancel h).symm h14, fun h => absurd (Nat.add_left_cancel h).symm h24, fun h => absurd (Nat.add_left_cancel h).symm h34, fun _ => ⟨hlt, rfl, rfl⟩, fun h => absurd (Nat.add_left_cancel h) h45⟩
    · by_cases hlt : i < p1
      · have ht : t = 3 + g12 := by dsimp only [t]; rw [if_neg (by decide), if_neg (by decide), if_pos hlt, if_neg (by decide), if_neg (by decide)]
        have hv : v = z1 i := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_pos hlt, if_neg (by decide), if_neg (by decide)]
        rw [ht, hv]
        exact ⟨fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd (Nat.add_left_cancel h).symm h02, fun h => absurd (Nat.add_left_cancel h).symm h12, fun _ => ⟨hlt, rfl, rfl⟩, fun h => absurd (Nat.add_left_cancel h) h23, fun h => absurd (Nat.add_left_cancel h) h24, fun h => absurd (Nat.add_left_cancel h) h25⟩
      · have ht : t = 3 + g22 := by dsimp only [t]; rw [if_neg (by decide), if_neg (by decide), if_neg hlt, if_neg (by decide), if_neg (by decide)]
        have hv : v = z2 (i - p1) := by dsimp only [v]; rw [if_neg (by decide), if_neg (by decide), if_neg hlt, if_neg (by decide), if_neg (by decide)]
        rw [ht, hv]
        exact ⟨fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd h (Nat.ne_of_gt (by omega)), fun h => absurd (Nat.add_left_cancel h).symm h05, fun h => absurd (Nat.add_left_cancel h).symm h15, fun h => absurd (Nat.add_left_cancel h).symm h25, fun h => absurd (Nat.add_left_cancel h).symm h35, fun h => absurd (Nat.add_left_cancel h).symm h45, fun _ => ⟨hlt, rfl, rfl⟩⟩
  have hd2 := hdet i2 q2 hi2 hq2
  rcases (show q1 = 0 ∨ q1 = 1 ∨ q1 = 2 ∨ q1 = 3 ∨ q1 = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte] at htag heq; have ⟨hq', hv'⟩ := hd2.1 htag.symm; exact ⟨by omega, hq'.symm⟩
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at htag heq; have ⟨hq', hv'⟩ := hd2.2.1 htag.symm; exact ⟨by omega, hq'.symm⟩
  · by_cases h1 : i1 < p1 <;> simp only [Nat.reduceEqDiff, h1, ↓reduceIte] at htag heq
    · have ⟨h2, hq', hv'⟩ := hd2.2.2.1 htag.symm; exact ⟨hx1 i1 h1 i2 h2 (heq.trans hv'), hq'.symm⟩
    · have ⟨h2, hq', hv'⟩ := hd2.2.2.2.2.2.1 htag.symm; have := hx2 _ (by omega) _ (by omega) (heq.trans hv'); exact ⟨by omega, hq'.symm⟩
  · by_cases h1 : i1 < p1 <;> simp only [Nat.reduceEqDiff, h1, ↓reduceIte] at htag heq
    · have ⟨h2, hq', hv'⟩ := hd2.2.2.2.1 htag.symm; exact ⟨hy1 i1 h1 i2 h2 (heq.trans hv'), hq'.symm⟩
    · have ⟨h2, hq', hv'⟩ := hd2.2.2.2.2.2.2.1 htag.symm; have := hy2 _ (by omega) _ (by omega) (heq.trans hv'); exact ⟨by omega, hq'.symm⟩
  · by_cases h1 : i1 < p1 <;> simp only [Nat.reduceEqDiff, h1, ↓reduceIte] at htag heq
    · have ⟨h2, hq', hv'⟩ := hd2.2.2.2.2.1 htag.symm; exact ⟨hz1 i1 h1 i2 h2 (heq.trans hv'), hq'.symm⟩
    · have ⟨h2, hq', hv'⟩ := hd2.2.2.2.2.2.2.2 htag.symm; have := hz2 _ (by omega) _ (by omega) (heq.trans hv'); exact ⟨by omega, hq'.symm⟩

set_option maxHeartbeats 1600000 in
lemma hasStateU_of_checkBandSpec1Swap (sp : BandSpec1Swap) (k : ℤ) (hk : sp.kmin ≤ k)
    (hchk : checkBandSpec1Swap sp = true) :
    HasStateU [3] (List.replicate (sp.p1Aff.eval k 0 + sp.p2Aff.eval k 0).toNat 5) := by
  have hq : (0 : ℤ) < 1 := by omega
  have hlo : (0 : ℤ) * k + 0 ≤ 1 * 0 := by omega
  have hhi : (1 : ℤ) * 0 ≤ 0 * k + 0 := by omega
  dsimp only [checkBandSpec1Swap] at hchk
  cases htp : sp.buildTaggedPcs with | none => rw [htp] at hchk; simp at hchk | some tpcs =>
  rw [htp] at hchk; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hperm_nd⟩, hhs1⟩, hhs4⟩, hp1_ge6⟩, hp1_s6⟩, hp1_r6⟩, hp1_n2⟩, hp1_n3⟩, hp2_ge6⟩, hp2_s6⟩, hp2_r6⟩, hp2_n2⟩, hp2_n3⟩, hend⟩, htrap⟩
  have hp1_ge := linGeBool_sound hq hq hk hlo hhi hp1_ge6
  have hp2_ge := linGeBool_sound hq hq hk hlo hhi hp2_ge6
  let p1 := (sp.p1Aff.eval k 0).toNat; let p2 := (sp.p2Aff.eval k 0).toNat; let b := p1 + p2; let M := 5 * b + 3
  have hp1_eq : sp.p1Aff.eval k 0 = (p1 : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hp2_eq : sp.p2Aff.eval k 0 = (p2 : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [show (sp.p1Aff.eval k 0 + sp.p2Aff.eval k 0).toNat = b by omega]
  have hp1_m6 : p1 % 6 = sp.r1_6 := by
    have : (p1 : ℤ) = sp.r1 + 6 * ((sp.step1 / 6) * k) := by
      have h1 : (p1 : ℤ) = sp.r1 + sp.step1 * k := by rw [← hp1_eq]; simp [BandSpec1Swap.p1Aff, Aff3.eval]
      rw [h1, ← mul_assoc, show 6 * (sp.step1 / 6) = sp.step1 by omega]
    omega
  have hp2_m6 : p2 % 6 = sp.r2_6 := by
    have : (p2 : ℤ) = sp.r2 + 6 * ((sp.step2 / 6) * k) := by
      have h1 : (p2 : ℤ) = sp.r2 + sp.step2 * k := by rw [← hp2_eq]; simp [BandSpec1Swap.p2Aff, Aff3.eval]
      rw [h1, ← mul_assoc, show 6 * (sp.step2 / 6) = sp.step2 by omega]
    omega
  have hp1_no2 : p1 % 6 = 2 → 8 ≤ p1 := fun h => by omega
  have hp1_no3 : p1 % 6 = 3 → 9 ≤ p1 := fun h => by omega
  have hp2_no2 : p2 % 6 = 2 → 8 ≤ p2 := fun h => by omega
  have hp2_no3 : p2 % 6 = 3 → 9 ≤ p2 := fun h => by omega
  let sz : ℕ → ℕ := fun bi => ((sp.slotSizeAff bi).eval k 0).toNat
  let st : ℕ → ℕ := fun bi => ((sp.slotStartAff bi).eval k 0).toNat
  let L_H : ℕ := (sp.LHAff.eval k 0).toNat
  have hsz_eq : ∀ bi, (sp.slotSizeAff bi).eval k 0 = (sz bi : ℤ) := fun bi => by dsimp only [sz, BandSpec1Swap.slotSizeAff]; split_ifs <;> omega
  have hsz_ge6 : ∀ bi, 6 ≤ sz bi := fun bi => by have := hsz_eq bi; dsimp only [BandSpec1Swap.slotSizeAff] at this; split_ifs at this <;> omega
  have hst_ge : ∀ bi, (b : ℤ) ≤ (sp.slotStartAff bi).eval k 0 := by
    intro bi; induction bi with
    | zero => dsimp only [BandSpec1Swap.slotStartAff]; split_ifs <;> simp only [Aff3.eval_aAdd, Aff3.eval_aC, hp1_eq, hp2_eq] <;> omega
    | succ n ih => dsimp only [BandSpec1Swap.slotStartAff]; have := hsz_eq n; split_ifs <;> simp only [Aff3.eval_aAdd, Aff3.eval_aC] <;> omega
  have hst_eq : ∀ bi, (sp.slotStartAff bi).eval k 0 = (st bi : ℤ) := fun bi => (Int.toNat_of_nonneg (by have := hst_ge bi; omega)).symm
  have hst_step : ∀ n, st (n + 1) = st n + sz n + (if sp.hs = n + 1 then 3 else 0) := fun n => by
    have h1 := hst_eq (n + 1); have h2 := hst_eq n; have h3 := hsz_eq n; dsimp only [BandSpec1Swap.slotStartAff] at h1
    by_cases he : sp.hs = n + 1
    · rw [if_pos (beq_iff_eq.mpr he)] at h1; simp only [Aff3.eval_aAdd, Aff3.eval_aC] at h1; rw [if_pos he]; omega
    · rw [if_neg (fun h => he (beq_iff_eq.mp h))] at h1; simp only [Aff3.eval_aAdd] at h1; rw [if_neg he]; omega
  have hLH_eq : sp.LHAff.eval k 0 = (L_H : ℤ) ∧ L_H = st (sp.hs - 1) + sz (sp.hs - 1) := by
    have h1 : sp.LHAff.eval k 0 = (st (sp.hs - 1) + sz (sp.hs - 1) : ℤ) := by
      dsimp only [BandSpec1Swap.LHAff]; rw [if_neg (fun h => by have := beq_iff_eq.mp h; omega)]; simp only [Aff3.eval_aAdd, hst_eq, hsz_eq]
    exact ⟨(Int.toNat_of_nonneg (by omega)).symm, by dsimp only [L_H]; omega⟩
  have hst_hs : st sp.hs = L_H + 3 := by have h := hst_step (sp.hs - 1); rw [show sp.hs - 1 + 1 = sp.hs by omega, if_pos rfl] at h; omega
  have hend_eq : st 5 + sz 5 - 1 = M - 1 - b := by
    have hv := congrArg (fun a => a.eval k 0) hend; simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aSc, Aff3.eval_aC, hst_eq, hsz_eq, hp1_eq, hp2_eq] at hv; omega
  have hst_mono : ∀ i j, i < j → st i + sz i ≤ st j := by
    intro i j hlt; induction j with | zero => omega | succ n ih =>
    have hn := hst_step n; by_cases he : i = n; subst he; split_ifs at hn <;> omega; have := ih (by omega); omega
  let swOld : ℕ := if sp.swRight then L_H + 3 else L_H - 1
  let swNew : ℕ := if sp.swRight then L_H + 2 else L_H
  have hswTarget : sp.swapTargetAff.eval k 0 = (swOld : ℤ) := by
    have := hst_ge (sp.hs - 1); have := hsz_ge6 (sp.hs - 1); dsimp only [BandSpec1Swap.swapTargetAff, swOld]
    cases sp.swRight <;> simp only [Bool.false_eq_true, ↓reduceIte, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hLH_eq.1] <;> omega
  have hswNew : sp.swapTargetAff.eval k 0 + sp.swapDelta = (swNew : ℤ) := by
    have := hst_ge (sp.hs - 1); have := hsz_ge6 (sp.hs - 1); dsimp only [BandSpec1Swap.swapDelta, swNew]; rw [hswTarget]; dsimp only [swOld]
    cases sp.swRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  let evalBand : Fin 6 → Fin 3 → ℕ → Fin 4 → ℕ → ℕ := fun bi md p s j =>
    let orig := bandVal p (st bi.1) (M - 1) (bi.1 == 5) sp.m1e md s j
    if bi.1 = sp.swapSlot ∧ orig = swOld then swNew else orig
  have hnd : sp.g1_0.1 ≠ sp.g1_1.1 ∧ sp.g1_0.1 ≠ sp.g1_2.1 ∧ sp.g1_0.1 ≠ sp.g2_0.1 ∧ sp.g1_0.1 ≠ sp.g2_1.1 ∧ sp.g1_0.1 ≠ sp.g2_2.1 ∧
             sp.g1_1.1 ≠ sp.g1_2.1 ∧ sp.g1_1.1 ≠ sp.g2_0.1 ∧ sp.g1_1.1 ≠ sp.g2_1.1 ∧ sp.g1_1.1 ≠ sp.g2_2.1 ∧
             sp.g1_2.1 ≠ sp.g2_0.1 ∧ sp.g1_2.1 ≠ sp.g2_1.1 ∧ sp.g1_2.1 ≠ sp.g2_2.1 ∧
             sp.g2_0.1 ≠ sp.g2_1.1 ∧ sp.g2_0.1 ≠ sp.g2_2.1 ∧ sp.g2_1.1 ≠ sp.g2_2.1 := by
    simp only [BandSpec1Swap.slotList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hperm_nd
    rcases hperm_nd with ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hslot_g1 : ∀ bi : Fin 6, bi ∈ [sp.g1_0, sp.g1_1, sp.g1_2] → sz bi.1 = p1 := fun bi hm => by
    have h := hsz_eq bi.1; dsimp only [BandSpec1Swap.slotSizeAff] at h
    rcases List.mem_cons.mp hm with rfl | hm <;> [skip; rcases List.mem_cons.mp hm with rfl | hm] <;>
      try (rcases List.mem_singleton.mp hm with rfl)
    all_goals simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, hp1_eq] at h; omega
  have hslot_g2 : ∀ bi : Fin 6, bi ∈ [sp.g2_0, sp.g2_1, sp.g2_2] → sz bi.1 = p2 := fun bi hm => by
    have h := hsz_eq bi.1; dsimp only [BandSpec1Swap.slotSizeAff] at h
    have hne : bi.1 ≠ sp.g1_0.1 ∧ bi.1 ≠ sp.g1_1.1 ∧ bi.1 ≠ sp.g1_2.1 := by
      rcases List.mem_cons.mp hm with rfl | hm <;> [exact ⟨hnd.2.2.1.symm, hnd.2.2.2.2.2.2.1.symm, hnd.2.2.2.2.2.2.2.2.2.1.symm⟩;
        rcases List.mem_cons.mp hm with rfl | hm]
      · exact ⟨hnd.2.2.2.1.symm, hnd.2.2.2.2.2.2.2.1.symm, hnd.2.2.2.2.2.2.2.2.2.2.1.symm⟩
      · rcases List.mem_singleton.mp hm with rfl; exact ⟨hnd.2.2.2.2.1.symm, hnd.2.2.2.2.2.2.2.2.1.symm, hnd.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    rw [if_neg (by simp [hne.1, hne.2.1, hne.2.2]), hp2_eq] at h; omega
  have hst_b : ∀ bi, b ≤ st bi := fun bi => by have := hst_ge bi; have := hst_eq bi; omega
  have hsw_t : (sp.swRight = true → swOld = L_H + 3 ∧ swNew = L_H + 2) ∧
      (sp.swRight = false → swOld = L_H - 1 ∧ swNew = L_H) := by
    dsimp only [swNew, swOld]; cases sp.swRight <;> simp
  clear_value st sz L_H swOld swNew
  have hLH_rng : b + 6 ≤ L_H ∧ L_H + 3 + 6 ≤ M - 1 - b := by
    have h1 := hst_b (sp.hs - 1); have h2 := hsz_ge6 (sp.hs - 1); have h3 := hst_mono sp.hs 5 (by omega)
    have h4 := hsz_ge6 sp.hs; have h5 := hsz_ge6 5; have h6 := hLH_eq.2
    clear htp htrap hperm_nd hp1_ge6 hp1_s6 hp1_r6 hp1_n2 hp1_n3 hp2_ge6 hp2_s6 hp2_r6 hp2_n2 hp2_n3 hend hnd hslot_g1 hslot_g2 hst_step hst_ge hst_eq hsz_eq hswTarget hswNew
    omega
  have hsw_rng : b ≤ swNew ∧ swNew < M - 1 - b ∧ L_H ≤ swNew ∧ swNew < L_H + 3 ∧
      (sp.swRight = true → swOld = L_H + 3) ∧ (sp.swRight = false → swOld = L_H - 1) ∧
      ¬ ((sp.swRight = true ∧ (swNew = L_H ∨ swNew = L_H + 1 ∨ swNew = L_H + 3)) ∨
         (sp.swRight = false ∧ (swNew = L_H - 1 ∨ swNew = L_H + 1 ∨ swNew = L_H + 2))) := by
    cases hsw : sp.swRight
    · have ⟨h1, h2⟩ := hsw_t.2 hsw; rw [h1, h2]; refine ⟨by omega, by omega, by omega, by omega, fun h => Bool.noConfusion h, fun _ => rfl, ?_⟩; simp; omega
    · have ⟨h1, h2⟩ := hsw_t.1 hsw; rw [h1, h2]; refine ⟨by omega, by omega, by omega, by omega, fun _ => rfl, fun h => Bool.noConfusion h, ?_⟩; simp
  let isC3 : ℕ → Prop := isC3Aux sp.swRight L_H
  let regSlot : ℕ → ℕ := regSlotAux b M L_H sp.swapSlot swNew sp.swRight st sz
  have hslot_bnd : ∀ (bi : Fin 6) w, st bi.1 ≤ w → w < st bi.1 + sz bi.1 - (if bi.1 = 5 then 1 else 0) →
      (bi.1 < sp.hs → w < L_H) ∧ (sp.hs ≤ bi.1 → L_H + 3 ≤ w) ∧
      ((bi.1 = sp.swapSlot → w ≠ swOld) → ¬ isC3 w) ∧ w ≠ swNew := by
    intro bi w hw1 hw2
    have hltH : bi.1 < sp.hs → w < L_H := fun hlt => by
      have : st bi.1 + sz bi.1 ≤ L_H := by
        by_cases he : bi.1 = sp.hs - 1; rw [he]; omega; have := hst_mono bi.1 (sp.hs - 1) (by omega); omega
      rw [if_neg (by omega)] at hw2; omega
    have hgeH : sp.hs ≤ bi.1 → L_H + 3 ≤ w := fun hge => by
      have : L_H + 3 ≤ st bi.1 := by
        by_cases he : bi.1 = sp.hs; rw [he]; omega; have := hst_mono sp.hs bi.1 (by omega); omega
      omega
    have hdisj : w < L_H ∨ L_H + 3 ≤ w := by by_cases hlt : bi.1 < sp.hs; exact Or.inl (hltH hlt); exact Or.inr (hgeH (by omega))
    refine ⟨hltH, hgeH, fun hne hc3 => ?_, by omega⟩
    dsimp only [isC3, isC3Aux] at hc3
    rcases hc3 with ⟨hT, rfl | rfl | rfl⟩ | ⟨hF, rfl | rfl | rfl⟩ <;> try omega
    · have : bi.1 = sp.hs := by
        by_cases hlt : bi.1 < sp.hs; have := hltH hlt; omega
        by_cases hgt : sp.hs < bi.1; have := hst_mono sp.hs bi.1 hgt; have := hsz_ge6 sp.hs; omega; omega
      exact hne (by simp [BandSpec1Swap.swapSlot, hT, this]) (by have := hsw_rng.2.2.2.2.1 hT; omega)
    · have : bi.1 = sp.hs - 1 := by
        by_cases hlt : bi.1 < sp.hs - 1; have := hst_mono bi.1 (sp.hs - 1) hlt; have := hsz_ge6 (sp.hs - 1); rw [if_neg (by omega)] at hw2; omega
        by_cases hgt : sp.hs - 1 < bi.1; have := hgeH (by omega); omega; omega
      exact hne (by simp [BandSpec1Swap.swapSlot, hF, this]) (by have := hsw_rng.2.2.2.2.2.1 hF; omega)
  have heval_props : ∀ (bi : Fin 6) (md : Fin 3) (p : ℕ) (s : Fin 4),
      sz bi.1 = p → (p % 6 = 2 → 8 ≤ p) → (p % 6 = 3 → 9 ≤ p) →
      (∀ j < p, evalBand bi md p s j < M ∧ regSlot (evalBand bi md p s j) = 3 + bi.1) ∧
      (∀ j1 < p, ∀ j2 < p, evalBand bi md p s j1 = evalBand bi md p s j2 → j1 = j2) :=
    fun bi md p s hszp hp2' hp3' =>
      evalBand_props_aux hst_mono hst_b hsz_ge6 hend_eq hLH_rng hsw_rng
        (fun bi' w h1 h2 => ⟨(hslot_bnd bi' w h1 h2).2.2.1, (hslot_bnd bi' w h1 h2).2.2.2⟩)
        bi md p s hszp hp2' hp3'
  have hbuild_cov : ∀ (bi : Fin 6) (md : Fin 3) (pA : Aff3) (r6 r12 p : ℕ) (s : Fin 4) (out : List SymPiece),
      pA.eval k 0 = (p : ℤ) → p % 6 = r6 → r6 ≠ 2 → r6 ≠ 3 → sp.buildBand bi md pA r6 r12 s = some out →
      SymCov out k 0 p (fun j => (evalBand bi md p s j : ℤ)) := by
    intro bi md pA r6 r12 p s out hpA hpm6 hr6_2 hr6_3 hopt
    have hMm1 : (aSub (aAdd (aSc 5 (aAdd sp.p1Aff sp.p2Aff)) (aC 3)) (aC 1)).eval k 0 = ((M - 1 : ℕ) : ℤ) := by
      simp only [Aff3.eval_aSub, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hp1_eq, hp2_eq]; omega
    simp only [BandSpec1Swap.buildBand, bind, Option.bind] at hopt
    cases hraw : symBandAff (bi.1 == 5) sp.m1e md pA r6 r12 s (sp.slotStartAff bi.1) _ sp.kmin 0 1 0 0 1 0 with
    | none => rw [hraw] at hopt; cases hopt
    | some raw =>
      rw [hraw] at hopt; dsimp only at hopt
      have hrc := symBandAff_cov hq hq hk hlo hhi hpA (hst_eq bi.1) hMm1 hpm6 (fun h => by omega) (fun h => by omega) (fun h => by omega) hraw
      by_cases hbi_sw : (bi.1 == sp.swapSlot) = true
      · rw [if_pos hbi_sw] at hopt; have hcov' := splitShiftValList_cov hk hrc hopt
        intro j hj; rcases hcov' j hj with ⟨q, hqm, hq0, hqlo, hqhi, hqeq⟩
        refine ⟨q, hqm, hq0, hqlo, hqhi, ?_⟩; rw [← hqeq]; dsimp only [evalBand]; rw [hswNew, hswTarget]
        by_cases he : bandVal p (st bi.1) (M - 1) (bi.1 == 5) sp.m1e md s j = swOld
        · rw [if_pos ⟨beq_iff_eq.mp hbi_sw, he⟩, if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hbi_sw] at hopt; cases hopt; intro j hj; rcases hrc j hj with ⟨q, hqm, hq0, hqlo, hqhi, hqeq⟩
        exact ⟨q, hqm, hq0, hqlo, hqhi, by dsimp only [evalBand]; rw [if_neg (fun h => hbi_sw (beq_iff_eq.mpr h.1))]; exact hqeq⟩
  simp only [checkTrapezoidBool, Bool.and_eq_true, List.all_eq_true] at htrap
  have hpc_snd : ∀ tp ∈ tpcs, 0 ≤ tp.2.lo.eval k 0 ∧ 1 ≤ tp.2.hi.eval k 0 - tp.2.lo.eval k 0 ∧
      (tp.2.normSingleton.toAP k 0).injectiveOn ∧ (tp.2.normSingleton.toAP k 0).absGe 1 := fun tp htm =>
    checkPieceBool_sound hq hq hk hlo hhi (by simp [Aff3.eval_aC]) (htrap.1 tp.2 (List.mem_map.mpr ⟨tp, htm, rfl⟩))
  let apPcs := tpcs.map (fun tp => (tp.1, tp.2.normSingleton.toAP k 0))
  have hpw_ap : (apPcs.map Prod.snd).Pairwise APPiece.separated := by
    simpa [apPcs, List.map_map, Function.comp_def] using checkAllPairSepFast_sound_sym hq hq hk hlo hhi
      (fun q hqm => by rcases List.mem_map.mp hqm with ⟨tp, htm, rfl⟩; exact ⟨(hpc_snd tp htm).1, (hpc_snd tp htm).2.1⟩) htrap.2
  let ks' : List ℕ := [3] ++ List.replicate b 5
  have hsum' : ks'.sum = M := by simp [ks', M]; omega
  let x1 := evalBand sp.g1_0 sp.m1_0 p1 sp.s1; let y1 := evalBand sp.g1_1 sp.m1_1 p1 sp.s1; let z1 := evalBand sp.g1_2 sp.m1_2 p1 sp.s1
  let x2 := evalBand sp.g2_0 sp.m2_0 p2 sp.s2; let y2 := evalBand sp.g2_1 sp.m2_1 p2 sp.s2; let z2 := evalBand sp.g2_2 sp.m2_2 p2 sp.s2
  have hx1_p := heval_props sp.g1_0 sp.m1_0 p1 sp.s1 (hslot_g1 _ (by simp)) hp1_no2 hp1_no3
  have hy1_p := heval_props sp.g1_1 sp.m1_1 p1 sp.s1 (hslot_g1 _ (by simp)) hp1_no2 hp1_no3
  have hz1_p := heval_props sp.g1_2 sp.m1_2 p1 sp.s1 (hslot_g1 _ (by simp)) hp1_no2 hp1_no3
  have hx2_p := heval_props sp.g2_0 sp.m2_0 p2 sp.s2 (hslot_g2 _ (by simp)) hp2_no2 hp2_no3
  have hy2_p := heval_props sp.g2_1 sp.m2_1 p2 sp.s2 (hslot_g2 _ (by simp)) hp2_no2 hp2_no3
  have hz2_p := heval_props sp.g2_2 sp.m2_2 p2 sp.s2 (hslot_g2 _ (by simp)) hp2_no2 hp2_no3
  let gVal : Vert ks' → ℕ := fun v =>
    if v.1.1 = 0 then
      if sp.swRight then (if v.2.1 = 0 then L_H else if v.2.1 = 1 then L_H + 3 else L_H + 1)
      else (if v.2.1 = 0 then L_H + 2 else if v.2.1 = 1 then L_H - 1 else L_H + 1)
    else let i := v.1.1 - 1
      if v.2.1 = 0 then i else if v.2.1 = 1 then M - 2 - i
      else if i < p1 then (if v.2.1 = 2 then x1 i else if v.2.1 = 3 then y1 i else z1 i)
      else (if v.2.1 = 2 then x2 (i - p1) else if v.2.1 = 3 then y2 (i - p1) else z2 (i - p1))
  let vTag : Vert ks' → ℕ := fun v =>
    if v.1.1 = 0 then 2
    else if v.2.1 = 0 then 0 else if v.2.1 = 1 then 1
    else if v.1.1 - 1 < p1 then (if v.2.1 = 2 then 3 + sp.g1_0.1 else if v.2.1 = 3 then 3 + sp.g1_1.1 else 3 + sp.g1_2.1)
    else (if v.2.1 = 2 then 3 + sp.g2_0.1 else if v.2.1 = 3 then 3 + sp.g2_1.1 else 3 + sp.g2_2.1)
  have hks0 : ∀ c : Fin ks'.length, c.1 = 0 → ks'[c] = 3 := fun c hc => by simp only [Fin.getElem_fin, ks', hc]; rfl
  have hks5 : ∀ c : Fin ks'.length, c.1 ≠ 0 → ks'[c] = 5 := fun c hc => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hgVal_lt : ∀ v : Vert ks', gVal v < M := fun v => by
    clear htp htrap hpc_snd hpw_ap hbuild_cov hnd hslot_bnd heval_props hslot_g1 hslot_g2 hst_mono hst_step hst_ge hst_eq hsz_eq hst_hs hp1_eq hp2_eq hp1_m6 hp2_m6
    have hv1 := v.1.2; simp only [ks', List.length_append, List.length_singleton, List.length_replicate] at hv1; dsimp only [gVal]
    by_cases h0 : v.1.1 = 0
    · rw [if_pos h0]; by_cases hsw : sp.swRight = true
      · rw [if_pos hsw]; split_ifs <;> omega
      · rw [if_neg hsw]; split_ifs <;> omega
    · rw [if_neg h0]; split_ifs with _ _ hp
      · omega
      · omega
      · exact (hx1_p.1 _ hp).1
      · exact (hy1_p.1 _ hp).1
      · exact (hz1_p.1 _ hp).1
      · exact (hx2_p.1 _ (by omega)).1
      · exact (hy2_p.1 _ (by omega)).1
      · exact (hz2_p.1 _ (by omega)).1
  have hreg_eq : ∀ v : Vert ks', regSlot (gVal v) = vTag v := fun v => by
    clear htp htrap hpc_snd hpw_ap hbuild_cov hnd hslot_bnd heval_props hslot_g1 hslot_g2 hst_mono hst_step hst_ge hst_eq hsz_eq hst_hs hp1_eq hp2_eq hp1_m6 hp2_m6 hgVal_lt
    have hv1 := v.1.2; simp only [ks', List.length_append, List.length_singleton, List.length_replicate] at hv1; dsimp only [gVal, vTag]
    by_cases h0 : v.1.1 = 0
    · rw [if_pos h0, if_pos h0]; by_cases hsw : sp.swRight = true
      · rw [if_pos hsw]; split_ifs <;> (dsimp only [regSlot, regSlotAux]; rw [if_neg (by omega), if_neg (by omega), if_pos (by simp [isC3Aux, hsw])])
      · have hswF : sp.swRight = false := Bool.eq_false_iff.mpr hsw
        rw [if_neg hsw]; split_ifs <;> (dsimp only [regSlot, regSlotAux]; rw [if_neg (by omega), if_neg (by omega), if_pos (by simp [isC3Aux, hswF])])
    · rw [if_neg h0, if_neg h0]; by_cases p0 : v.2.1 = 0
      · rw [if_pos p0, if_pos p0]; dsimp only [regSlot, regSlotAux]; rw [if_pos (by omega)]
      · rw [if_neg p0, if_neg p0]; by_cases p1' : v.2.1 = 1
        · rw [if_pos p1', if_pos p1']; dsimp only [regSlot, regSlotAux]; rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_neg p1', if_neg p1']; by_cases hp : v.1.1 - 1 < p1
          · rw [if_pos hp, if_pos hp]; split_ifs
            · exact (hx1_p.1 _ hp).2
            · exact (hy1_p.1 _ hp).2
            · exact (hz1_p.1 _ hp).2
          · rw [if_neg hp, if_neg hp]; split_ifs
            · exact (hx2_p.1 _ (by omega)).2
            · exact (hy2_p.1 _ (by omega)).2
            · exact (hz2_p.1 _ (by omega)).2
  have hgVal_inj : Function.Injective gVal := by
    refine inj_of_tag gVal vTag regSlot hreg_eq ?_
    clear htp htrap hpc_snd hpw_ap hbuild_cov hslot_bnd heval_props hslot_g1 hslot_g2 hst_mono hst_step hst_ge hst_eq hsz_eq hst_hs hp1_eq hp2_eq hp1_m6 hp2_m6 hgVal_lt hreg_eq
    intro v₁ v₂ htag heq; have hv1 := v₁.1.2; have hv2 := v₂.1.2; have hp1v := v₁.2.2; have hp2v := v₂.2.2
    simp only [ks', List.length_append, List.length_singleton, List.length_replicate] at hv1 hv2
    dsimp only [vTag] at htag; dsimp only [gVal] at heq
    by_cases h1 : v₁.1.1 = 0 <;> by_cases h2 : v₂.1.1 = 0
    · rw [if_pos h1, if_pos h2] at heq; have hl1 := hks0 v₁.1 h1; have hl2 := hks0 v₂.1 h2; simp only [Fin.getElem_fin] at hp1v hp2v hl1 hl2
      by_cases hsw : sp.swRight = true
      · rw [if_pos hsw, if_pos hsw] at heq; split_ifs at heq <;> exact vert_ext (by omega) (by omega)
      · rw [if_neg hsw, if_neg hsw] at heq; split_ifs at heq <;> exact vert_ext (by omega) (by omega)
    · rw [if_pos h1, if_neg h2] at htag; split_ifs at htag <;> omega
    · rw [if_neg h1, if_pos h2] at htag; split_ifs at htag <;> omega
    · rw [if_neg h1, if_neg h2] at heq htag; have hl1 := hks5 v₁.1 h1; have hl2 := hks5 v₂.1 h2; simp only [Fin.getElem_fin] at hp1v hp2v hl1 hl2
      have ⟨hi, hq'⟩ := tag1Swap_inj hnd hx1_p.2 hy1_p.2 hz1_p.2 hx2_p.2 hy2_p.2 hz2_p.2
        (show v₁.1.1 - 1 < p1 + p2 by omega) (show v₂.1.1 - 1 < p1 + p2 by omega)
        (show v₁.2.1 < 5 by omega) (show v₂.2.1 < 5 by omega) (show p1 + p2 < M - 1 by omega) htag heq
      exact vert_ext (by omega) hq'
  have hcov_ap : ∀ v : Vert ks', ∃ (idx : Fin apPcs.length) (j : ℕ),
      (apPcs[idx]).2.lo ≤ j ∧ j < (apPcs[idx]).2.hi ∧
      ((gVal (next v) : ℤ) - gVal v) = (apPcs[idx]).2.sl * (j : ℤ) + (apPcs[idx]).2.off ∧
      (v.1.1 = 0 → (apPcs[idx]).1.1 = 10 + v.2.1 ∧ j = 0) ∧
      (v.1.1 ≠ 0 → v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = v.2.1 ∧ j = v.1.1 - 1) ∧
      (v.1.1 ≠ 0 → ¬ v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = 5 + v.2.1 ∧ j = v.1.1 - 1 - p1) := by
    simp only [BandSpec1Swap.buildTaggedPcs, bind, Option.bind] at htp
    rcases Option.bind_eq_some_iff.mp htp with ⟨x1P, hx1o, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨y1P, hy1o, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨z1P, hz1o, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨x2P, hx2o, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨y2P, hy2o, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨z2P, hz2o, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d1, hd1, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d2, hd2, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d3, hd3, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d4, hd4, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d6, hd6, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d7, hd7, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d8, hd8, htp⟩
    rcases Option.bind_eq_some_iff.mp htp with ⟨d9, hd9, htp⟩
    have htp_eq := Option.some.inj htp
    let Mm2 := aSub (aAdd (aSc 5 (aAdd sp.p1Aff sp.p2Aff)) (aC 3)) (aC 2)
    have hMm2_eq : Mm2.eval k 0 = ((M - 2 : ℕ) : ℤ) := by simp only [Mm2, Aff3.eval_aSub, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hp1_eq, hp2_eq]; omega
    have hcx1 := hbuild_cov sp.g1_0 sp.m1_0 sp.p1Aff sp.r1_6 sp.r1_12 p1 sp.s1 x1P hp1_eq hp1_m6 hp1_n2 hp1_n3 hx1o
    have hcy1 := hbuild_cov sp.g1_1 sp.m1_1 sp.p1Aff sp.r1_6 sp.r1_12 p1 sp.s1 y1P hp1_eq hp1_m6 hp1_n2 hp1_n3 hy1o
    have hcz1 := hbuild_cov sp.g1_2 sp.m1_2 sp.p1Aff sp.r1_6 sp.r1_12 p1 sp.s1 z1P hp1_eq hp1_m6 hp1_n2 hp1_n3 hz1o
    have hcx2 := hbuild_cov sp.g2_0 sp.m2_0 sp.p2Aff sp.r2_6 sp.r2_12 p2 sp.s2 x2P hp2_eq hp2_m6 hp2_n2 hp2_n3 hx2o
    have hcy2 := hbuild_cov sp.g2_1 sp.m2_1 sp.p2Aff sp.r2_6 sp.r2_12 p2 sp.s2 y2P hp2_eq hp2_m6 hp2_n2 hp2_n3 hy2o
    have hcz2 := hbuild_cov sp.g2_2 sp.m2_2 sp.p2Aff sp.r2_6 sp.r2_12 p2 sp.s2 z2P hp2_eq hp2_m6 hp2_n2 hp2_n3 hz2o
    have hci1 : SymCov [{ lo := aC 0, hi := sp.p1Aff, sl := 1, off := aC 0 }] k 0 p1 (fun j => (j : ℤ)) := fun j hj =>
      ⟨{ lo := aC 0, hi := sp.p1Aff, sl := 1, off := aC 0 }, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by simp [Aff3.eval_aC]⟩
    have hct1 : SymCov [{ lo := aC 0, hi := sp.p1Aff, sl := -1, off := Mm2 }] k 0 p1 (fun j => ((M - 2 - j : ℕ) : ℤ)) := fun j hj =>
      ⟨{ lo := aC 0, hi := sp.p1Aff, sl := -1, off := Mm2 }, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by dsimp only; rw [hMm2_eq]; omega⟩
    have hci2 : SymCov [{ lo := aC 0, hi := sp.p2Aff, sl := 1, off := sp.p1Aff }] k 0 p2 (fun j => ((p1 + j : ℕ) : ℤ)) := fun j hj =>
      ⟨{ lo := aC 0, hi := sp.p2Aff, sl := 1, off := sp.p1Aff }, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [hp1_eq]; omega⟩
    have hct2 : SymCov [{ lo := aC 0, hi := sp.p2Aff, sl := -1, off := aSub Mm2 sp.p1Aff }] k 0 p2 (fun j => ((M - 2 - (p1 + j) : ℕ) : ℤ)) := fun j hj =>
      ⟨{ lo := aC 0, hi := sp.p2Aff, sl := -1, off := aSub Mm2 sp.p1Aff }, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [Aff3.eval_aSub, hMm2_eq, hp1_eq]; omega⟩
    have hlift : ∀ (kd : Fin 13) (s : SymPiece) (j : ℕ) (val : ℤ), (kd, s) ∈ tpcs →
        0 ≤ s.lo.eval k 0 → (s.lo.eval k 0).toNat ≤ j → j < (s.hi.eval k 0).toNat → val = s.sl * (j : ℤ) + s.off.eval k 0 →
        ∃ idx : Fin apPcs.length, (apPcs[idx]).1 = kd ∧ (apPcs[idx]).2.lo ≤ j ∧ j < (apPcs[idx]).2.hi ∧
          val = (apPcs[idx]).2.sl * (j : ℤ) + (apPcs[idx]).2.off := fun kd s j val hmem h0 hjlo hjhi hev => by
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi_lt, hget⟩
      have hbn := hpc_snd (kd, s) hmem; have hnorm := SymPiece.normSingleton_eval hbn.1 hbn.2.1 hjlo hjhi
      exact ⟨⟨i, by simp [apPcs, hi_lt]⟩, by simp [apPcs, hget], by simp [apPcs, hget, SymPiece.toAP, hnorm.2.1, hjlo],
        by simp [apPcs, hget, SymPiece.toAP, hnorm.2.2, hjhi], by simp only [apPcs, List.getElem_map, Fin.getElem_fin, hget, SymPiece.toAP]; rw [hev, hnorm.1]⟩
    intro v; have hv1 := v.1.2; have hv2 := v.2.2; simp only [ks', List.length_append, List.length_singleton, List.length_replicate] at hv1
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    by_cases h0 : v.1.1 = 0
    · have hL := hks0 v.1 h0; simp only [Fin.getElem_fin] at hv2 hL
      have hg : ∀ w : Vert ks', w.1 = v.1 → gVal w = if sp.swRight then (if w.2.1 = 0 then L_H else if w.2.1 = 1 then L_H + 3 else L_H + 1)
          else (if w.2.1 = 0 then L_H + 2 else if w.2.1 = 1 then L_H - 1 else L_H + 1) := fun w hw => by
        dsimp only [gVal]; rw [if_pos (by have := congrArg Fin.val hw; omega)]
      have hg1 := hg v rfl; have hg2 := hg (next v) rfl
      have hnp : (next v).2.1 = (v.2.1 + 1) % 3 := by rw [hnv]; simp only [Fin.getElem_fin]; split_ifs <;> omega
      have h0go : ∀ (kd : Fin 13) (d : ℤ), kd.1 = 10 + v.2.1 → (kd, ⟨aC 0, aC 1, 0, aC d⟩) ∈ tpcs → ((gVal (next v) : ℤ) - gVal v) = d →
          ∃ (idx : Fin apPcs.length) (j' : ℕ), (apPcs[idx]).2.lo ≤ j' ∧ j' < (apPcs[idx]).2.hi ∧
            ((gVal (next v) : ℤ) - gVal v) = (apPcs[idx]).2.sl * (j' : ℤ) + (apPcs[idx]).2.off ∧
            (v.1.1 = 0 → (apPcs[idx]).1.1 = 10 + v.2.1 ∧ j' = 0) ∧
            (v.1.1 ≠ 0 → v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = v.2.1 ∧ j' = v.1.1 - 1) ∧
            (v.1.1 ≠ 0 → ¬ v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = 5 + v.2.1 ∧ j' = v.1.1 - 1 - p1) := fun kd d hkd hm hd => by
        rcases hlift kd ⟨aC 0, aC 1, 0, aC d⟩ 0 ((gVal (next v) : ℤ) - gVal v) hm (by simp [Aff3.eval_aC]) (by simp [Aff3.eval_aC]) (by simp [Aff3.eval_aC]) (by simp [Aff3.eval_aC, hd]) with ⟨idx, hk', h1, h2, hv'⟩
        exact ⟨idx, 0, h1, h2, hv', fun _ => ⟨by rw [hk', hkd], rfl⟩, fun hc => absurd h0 hc, fun hc => absurd h0 hc⟩
      rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 by omega) with vp | vp | vp <;>
        rcases Bool.eq_false_or_eq_true sp.swRight with hsw | hsw
      · exact h0go 10 3 (by simp [vp]) (by rw [← htp_eq]; simp [hsw]) (by simp [hg1, hg2, vp, hnp, hsw])
      · exact h0go 10 (-3) (by simp [vp]) (by rw [← htp_eq]; simp [hsw]) (by simp [hg1, hg2, vp, hnp, hsw]; omega)
      · exact h0go 11 (-2) (by simp [vp]) (by rw [← htp_eq]; simp [hsw]) (by simp [hg1, hg2, vp, hnp, hsw])
      · exact h0go 11 2 (by simp [vp]) (by rw [← htp_eq]; simp [hsw]) (by simp [hg1, hg2, vp, hnp, hsw]; omega)
      · exact h0go 12 (-1) (by simp [vp]) (by rw [← htp_eq]; simp [hsw]) (by simp [hg1, hg2, vp, hnp, hsw])
      · exact h0go 12 1 (by simp [vp]) (by rw [← htp_eq]; simp [hsw]) (by simp [hg1, hg2, vp, hnp, hsw])
    · have hL := hks5 v.1 h0; simp only [Fin.getElem_fin] at hv2 hL
      have hnp : (next v).2.1 = (v.2.1 + 1) % 5 := by rw [hnv]; simp only [Fin.getElem_fin]; split_ifs <;> omega
      by_cases hp : v.1.1 - 1 < p1
      · let j := v.1.1 - 1
        have hg : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then j else if w.2.1 = 1 then M - 2 - j
            else if w.2.1 = 2 then x1 j else if w.2.1 = 3 then y1 j else z1 j := fun w hw => by
          have hw1 := congrArg Fin.val hw; dsimp only [gVal]; rw [if_neg (by omega), hw1]; split_ifs <;> rfl
        have hg1 := hg v rfl; have hg2 := hg (next v) rfl
        have hgo : ∀ (kd : Fin 13) (sub : List SymPiece) (f : ℕ → ℤ), kd.1 = v.2.1 →
            (∀ s ∈ sub, (kd, s) ∈ tpcs) → SymCov sub k 0 p1 f → ((gVal (next v) : ℤ) - gVal v) = f j →
            ∃ (idx : Fin apPcs.length) (j' : ℕ), (apPcs[idx]).2.lo ≤ j' ∧ j' < (apPcs[idx]).2.hi ∧
              ((gVal (next v) : ℤ) - gVal v) = (apPcs[idx]).2.sl * (j' : ℤ) + (apPcs[idx]).2.off ∧
              (v.1.1 = 0 → (apPcs[idx]).1.1 = 10 + v.2.1 ∧ j' = 0) ∧
              (v.1.1 ≠ 0 → v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = v.2.1 ∧ j' = v.1.1 - 1) ∧
              (v.1.1 ≠ 0 → ¬ v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = 5 + v.2.1 ∧ j' = v.1.1 - 1 - p1) := fun kd sub f hkd hsub hcov hfv => by
          rcases hcov j hp with ⟨s, hsm, hs0, hsl, hsh, hsev⟩
          rcases hlift kd s j _ (hsub s hsm) hs0 hsl hsh (hfv.trans hsev) with ⟨idx, hk', h1, h2, hv'⟩
          exact ⟨idx, j, h1, h2, hv', fun hc => absurd hc h0, fun _ _ => ⟨by rw [hk', hkd], rfl⟩, fun _ hc => absurd hp hc⟩
        rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 = 3 ∨ v.2.1 = 4 by omega) with vp | vp | vp | vp | vp
        · exact hgo 0 [⟨aC 0, sp.p1Aff, -2, Mm2⟩] (fun i => -2 * (i : ℤ) + ((M - 2 : ℕ) : ℤ)) (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp at hs; subst hs; simp [Mm2])
            (fun i hi => ⟨⟨aC 0, sp.p1Aff, -2, Mm2⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by dsimp only; rw [hMm2_eq]⟩)
            (by simp [hg1, hg2, vp, hnp]; omega)
        · exact hgo 1 d1 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hcx1 hct1 hd1) (by simp [hg1, hg2, vp, hnp, x1])
        · exact hgo 2 d2 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hcy1 hcx1 hd2) (by simp [hg1, hg2, vp, hnp, x1, y1])
        · exact hgo 3 d3 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hcz1 hcy1 hd3) (by simp [hg1, hg2, vp, hnp, y1, z1])
        · exact hgo 4 d4 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hci1 hcz1 hd4) (by simp [hg1, hg2, vp, hnp, z1])
      · let j := v.1.1 - 1 - p1; have hj : j < p2 := by omega
        have hg : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then p1 + j else if w.2.1 = 1 then M - 2 - (p1 + j)
            else if w.2.1 = 2 then x2 j else if w.2.1 = 3 then y2 j else z2 j := fun w hw => by
          have hw1 := congrArg Fin.val hw; have he : p1 + j = v.1.1 - 1 := by omega
          dsimp only [gVal]; rw [if_neg (by omega), hw1]; split_ifs <;> first | exact he.symm | (rw [he]) | rfl
        have hg1 := hg v rfl; have hg2 := hg (next v) rfl
        have hgo : ∀ (kd : Fin 13) (sub : List SymPiece) (f : ℕ → ℤ), kd.1 = 5 + v.2.1 →
            (∀ s ∈ sub, (kd, s) ∈ tpcs) → SymCov sub k 0 p2 f → ((gVal (next v) : ℤ) - gVal v) = f j →
            ∃ (idx : Fin apPcs.length) (j' : ℕ), (apPcs[idx]).2.lo ≤ j' ∧ j' < (apPcs[idx]).2.hi ∧
              ((gVal (next v) : ℤ) - gVal v) = (apPcs[idx]).2.sl * (j' : ℤ) + (apPcs[idx]).2.off ∧
              (v.1.1 = 0 → (apPcs[idx]).1.1 = 10 + v.2.1 ∧ j' = 0) ∧
              (v.1.1 ≠ 0 → v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = v.2.1 ∧ j' = v.1.1 - 1) ∧
              (v.1.1 ≠ 0 → ¬ v.1.1 - 1 < p1 → (apPcs[idx]).1.1 = 5 + v.2.1 ∧ j' = v.1.1 - 1 - p1) := fun kd sub f hkd hsub hcov hfv => by
          rcases hcov j hj with ⟨s, hsm, hs0, hsl, hsh, hsev⟩
          rcases hlift kd s j _ (hsub s hsm) hs0 hsl hsh (hfv.trans hsev) with ⟨idx, hk', h1, h2, hv'⟩
          exact ⟨idx, j, h1, h2, hv', fun hc => absurd hc h0, fun _ hc => absurd hc hp, fun _ _ => ⟨by rw [hk', hkd], rfl⟩⟩
        rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 = 3 ∨ v.2.1 = 4 by omega) with vp | vp | vp | vp | vp
        · exact hgo 5 [⟨aC 0, sp.p2Aff, -2, aSub Mm2 (aSc 2 sp.p1Aff)⟩] (fun i => -2 * (i : ℤ) + (((M - 2 : ℕ) : ℤ) - 2 * (p1 : ℤ))) (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp at hs; subst hs; simp [Mm2])
            (fun i hi => ⟨⟨aC 0, sp.p2Aff, -2, aSub Mm2 (aSc 2 sp.p1Aff)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [Aff3.eval_aSub, hMm2_eq, Aff3.eval_aSc, hp1_eq]⟩)
            (by simp [hg1, hg2, vp, hnp]; omega)
        · exact hgo 6 d6 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hcx2 hct2 hd6) (by simp [hg1, hg2, vp, hnp, x2])
        · exact hgo 7 d7 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hcy2 hcx2 hd7) (by simp [hg1, hg2, vp, hnp, x2, y2])
        · exact hgo 8 d8 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hcz2 hcy2 hd8) (by simp [hg1, hg2, vp, hnp, y2, z2])
        · exact hgo 9 d9 _ (by simp [vp]) (fun s hs => by rw [← htp_eq]; simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hq hq hk hlo hhi hci2 hcz2 hd9) (by simp [hg1, hg2, vp, hnp, z2])
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hsum']; exact hgVal_lt v⟩
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr
      ⟨fun _ _ h => hgVal_inj (congrArg Fin.val h), by rw [card_vert_eq_sum, Fintype.card_fin]⟩)
  refine ⟨fun _ => by simp, f', ?_, fun i => ⟨?_, ?_⟩⟩
  · intro v₁ v₂ hdiff
    rcases hcov_ap v₁ with ⟨idx1, j1, h1lo, h1hi, hval1, h1c0, h1g1, h1g2⟩
    rcases hcov_ap v₂ with ⟨idx2, j2, h2lo, h2hi, hval2, h2c0, h2g1, h2g2⟩
    have hveq : (apPcs[idx1]).2.sl * (j1 : ℤ) + (apPcs[idx1]).2.off = (apPcs[idx2]).2.sl * (j2 : ℤ) + (apPcs[idx2]).2.off := by rw [← hval1, ← hval2]; exact hdiff
    have hidx_eq := pair_idx_eq_of_pairwise_separated hpw_ap ⟨j1, h1lo, h1hi, rfl⟩ ⟨j2, h2lo, h2hi, hveq⟩
    subst hidx_eq
    rcases List.mem_map.mp (List.getElem_mem idx1.2) with ⟨tp, htm, hteq⟩
    have hj_eq := APPiece.index_eq_of_eval_eq (by simp only [Fin.getElem_fin]; rw [← congrArg Prod.snd hteq]; exact (hpc_snd tp htm).2.2.1) h1lo h1hi h2lo h2hi hveq
    have hbnd : ∀ v : Vert ks', v.2.1 < 5 := fun v => by
      have hv2 := v.2.2; by_cases h0 : v.1.1 = 0
      · have := hks0 v.1 h0; simp only [Fin.getElem_fin] at hv2 this; omega
      · have := hks5 v.1 h0; simp only [Fin.getElem_fin] at hv2 this; omega
    have := hbnd v₁; have := hbnd v₂
    by_cases h1_0 : v₁.1.1 = 0 <;> by_cases h2_0 : v₂.1.1 = 0
    · have := h1c0 h1_0; have := h2c0 h2_0; exact vert_ext (by omega) (by omega)
    · have := h1c0 h1_0; by_cases h2p : v₂.1.1 - 1 < p1; have := h2g1 h2_0 h2p; omega; have := h2g2 h2_0 h2p; omega
    · have := h2c0 h2_0; by_cases h1p : v₁.1.1 - 1 < p1; have := h1g1 h1_0 h1p; omega; have := h1g2 h1_0 h1p; omega
    · by_cases h1p : v₁.1.1 - 1 < p1 <;> by_cases h2p : v₂.1.1 - 1 < p1
      · have := h1g1 h1_0 h1p; have := h2g1 h2_0 h2p; exact vert_ext (by omega) (by omega)
      · have := h1g1 h1_0 h1p; have := h2g2 h2_0 h2p; omega
      · have := h1g2 h1_0 h1p; have := h2g1 h2_0 h2p; omega
      · have := h1g2 h1_0 h1p; have := h2g2 h2_0 h2p; exact vert_ext (by omega) (by omega)
  · change gVal _ = i.1; dsimp only [gVal]; simp
  · change gVal _ = ks'.sum - 2 - i.1; rw [hsum']; dsimp only [gVal]; simp


def toF3' : ℕ → Fin 3 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
def toF4' : ℕ → Fin 4 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩

def mkSW (g10 g11 g12 g20 g21 g22 m10 m11 m12 m20 m21 m22 hs : ℕ) (sw : Bool)
    (r1 st1 r2 st2 : ℤ) (s1 s2 : ℕ) (m1e : Bool) (km : ℤ) : BandSpec1Swap :=
  { g1_0 := ⟨g10 % 6, Nat.mod_lt _ (by decide)⟩, g1_1 := ⟨g11 % 6, Nat.mod_lt _ (by decide)⟩, g1_2 := ⟨g12 % 6, Nat.mod_lt _ (by decide)⟩,
    g2_0 := ⟨g20 % 6, Nat.mod_lt _ (by decide)⟩, g2_1 := ⟨g21 % 6, Nat.mod_lt _ (by decide)⟩, g2_2 := ⟨g22 % 6, Nat.mod_lt _ (by decide)⟩,
    m1_0 := toF3' m10, m1_1 := toF3' m11, m1_2 := toF3' m12, m2_0 := toF3' m20, m2_1 := toF3' m21, m2_2 := toF3' m22,
    hs := hs, swRight := sw, r1 := r1, step1 := st1, r2 := r2, step2 := st2,
    r1_6 := (r1 % 6).toNat, r1_12 := (r1 % 12).toNat, r2_6 := (r2 % 6).toNat, r2_12 := (r2 % 12).toNat,
    s1 := toF4' s1, s2 := toF4' s2, m1e := m1e, kmin := km }

def regA1SwapSpecs : List BandSpec1Swap := [mkSW 0 1 5 3 2 4 0 2 1 0 2 1 3 true 1 6 (-1) 6 0 2 false 2,mkSW 0 1 5 2 4 3 0 2 1 0 2 1 4 true 0 6 1 6 0 0 false 2,mkSW 0 1 5 3 2 4 0 2 1 0 2 1 2 true 1 6 1 6 1 0 false 2,mkSW 0 1 5 2 4 3 0 2 1 0 2 1 1 false (-1) 6 4 6 1 1 false 2,mkSW 0 4 5 1 3 2 0 2 1 2 0 1 3 true 0 12 4 24 0 1 false 1,mkSW 0 4 5 1 3 2 0 2 1 2 0 1 3 true 5 12 11 24 0 1 false 1,mkSW 0 4 5 1 3 2 0 2 1 2 0 1 3 true 10 12 18 24 1 1 false 1,mkSW 0 1 5 2 4 3 0 2 1 0 2 1 4 true (-1) 6 6 6 3 0 false 2,mkSW 0 1 5 3 2 4 0 2 1 0 2 1 4 false 1 6 5 6 0 1 false 2,mkSW 0 1 5 2 4 3 0 2 1 0 2 1 4 true 1 6 6 6 3 0 false 2,mkSW 0 4 5 1 3 2 0 2 1 2 0 1 3 true 1 12 7 24 1 1 false 1,mkSW 0 4 5 1 3 2 0 2 1 2 0 1 3 true 7 12 13 24 1 1 false 1,mkSW 0 4 5 1 3 2 0 2 1 2 0 1 3 true 10 12 22 24 0 1 false 1,mkSW 0 1 5 3 2 4 0 2 1 0 2 1 4 false 4 6 5 6 0 1 false 2,mkSW 0 1 5 3 2 4 0 2 1 0 2 1 4 false 5 6 5 6 0 1 false 2,mkSW 0 1 5 2 4 3 0 2 1 0 2 1 4 true 5 6 6 6 3 0 false 2]

def check1SwapFrom24 (swSpecs : List BandSpec1Swap) : Bool :=
  (List.range 36).all fun r36 =>
    let minR : ℤ := if r36 < 24 || r36 == 28 || r36 == 32 then ((36 + r36 : ℕ) : ℤ) else (r36 : ℤ)
    swSpecs.any fun sp =>
      let r0 := sp.r1 + sp.r2
      let r1 := sp.step1 + sp.step2
      decide (0 < r1) && decide ((36 : ℤ) % r1 = 0) &&
      decide (((r36 : ℤ) - r0) % r1 = 0) &&
      decide (sp.kmin * r1 ≤ minR - r0)

private def regA1SwapSpecs_d : PLift (regA1SwapSpecs.all checkBandSpec1Swap = true) := ⟨by decide +kernel⟩
private def regA1SwapFrom24_d : PLift (check1SwapFrom24 regA1SwapSpecs = true) := ⟨by decide +kernel⟩
lemma regA1SwapSpecs_ok : regA1SwapSpecs.all checkBandSpec1Swap = true := regA1SwapSpecs_d.down
lemma regA1SwapFrom24_ok : check1SwapFrom24 regA1SwapSpecs = true := regA1SwapFrom24_d.down

theorem main_proof : OMA.R_arxiv_1908_11300_R2.H2 := by
  intro odd5 hodd h24 h28 h32
  rw [← hasCycleGDL_iff_hasGDL]
  have hInf := regA1SwapFrom24_ok
  simp only [check1SwapFrom24, List.all_eq_true, List.any_eq_true] at hInf
  rcases hInf (odd5.length % 36) (List.mem_range.mpr (Nat.mod_lt _ (by omega))) with ⟨sp, hmem, hok⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hr1_pos, h36_div⟩, hr36_div⟩, hkmin⟩
  have hchk := List.all_eq_true.mp regA1SwapSpecs_ok sp hmem
  let r0 := sp.r1 + sp.r2
  let r1 := sp.step1 + sp.step2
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
  have hminR : (if (odd5.length % 36 < 24 || (odd5.length % 36 == 28) || (odd5.length % 36 == 32)) = true
      then ((36 + odd5.length % 36 : ℕ) : ℤ) else ((odd5.length % 36 : ℕ) : ℤ)) ≤ (odd5.length : ℤ) := by
    by_cases hlt : (odd5.length % 36 < 24 || (odd5.length % 36 == 28) || (odd5.length % 36 == 32)) = true
    · rw [if_pos hlt]
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hlt
      rcases hlt with (h1 | h2) | h3 <;> omega
    · rw [if_neg hlt]; omega
  have hk_ge : sp.kmin ≤ k := by
    have : sp.kmin * r1 ≤ r1 * k := by dsimp only [r0, r1] at hmul hkmin ⊢; linarith
    nlinarith
  have hU := hasStateU_of_checkBandSpec1Swap sp k hk_ge hchk
  have hlen : (sp.p1Aff.eval k 0 + sp.p2Aff.eval k 0).toNat = odd5.length := by
    simp only [BandSpec1Swap.p1Aff, BandSpec1Swap.p2Aff, Aff3.eval, mul_zero, add_zero]
    have : sp.r1 + sp.step1 * k + (sp.r2 + sp.step2 * k) = r0 + r1 * k := by dsimp only [r0, r1]; ring
    rw [this, hmul]; omega
  rw [hlen] at hU
  simpa using lengthen_odds5 hodd hU

end HertzPicouleau

theorem OMA.solution : OMA.R_arxiv_1908_11300_R2.H2 := HertzPicouleau.main_proof

