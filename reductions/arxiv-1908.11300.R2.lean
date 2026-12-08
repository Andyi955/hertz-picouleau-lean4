import OMAStatements.S_arxiv_1908_11300

-- 4-way engine-separated reduction of arxiv-1908.11300 (Hertz-Picouleau conjecture).
-- Proves unconditionally:
--   1. Necessity: ¬ HasGDL [3] and ¬ HasGDL [2, 3]
--   2. Permutation invariance, bitmask verifier soundness, State U(k) & Dual State U'(k)
--   3. Theorem U (universal arbitrary lengthening of active odd cycles, exported as public lemma)
--   4. HP Lemmas 2 & 3 (stripping all even circuits C_{2k} and pairs 2 C_4) + 21 small base cases
-- Reducing the conjecture to 4 disjoint, independent subgoals (H1..H4):
--   H1: pure C_3 / C_4+C_3 bases (odd5 = []) and the RegC infinite half-space
--   H2: 1-swap infinite family for (c4 = false, t3 = 1, r >= 24, r != 28, r != 32)
--   H3: remaining odd-core band/finite cases for odd5.length % 12 in {0, 2, 5, 7, 9, 11}
--   H4: remaining odd-core band/finite cases for odd5.length % 12 in {1, 3, 4, 6, 8, 10}

namespace OMA.R_arxiv_1908_11300_R2

def H1 : Prop :=
  ∀ (c4 : Bool) (t3 : ℕ) (odd5 : List ℕ),
    (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) → 4 ≤ t3 + odd5.length →
    (odd5 = [] ∨
      (let p := (if c4 then [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
              else [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)]).getD ((t3 + odd5.length) % 12) (74, 36)
    p.1 ≤ t3 + odd5.length ∧ odd5.length + p.2 ≤ t3)) →
    OMA.S_arxiv_1908_11300.HasGDL
      (if c4 then 4 :: (List.replicate t3 3 ++ odd5) else List.replicate t3 3 ++ odd5)

def H2 : Prop :=
  ∀ (odd5 : List ℕ),
    (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) →
    24 ≤ odd5.length → odd5.length ≠ 28 → odd5.length ≠ 32 →
    OMA.S_arxiv_1908_11300.HasGDL (3 :: odd5)

def H3 : Prop :=
  (∀ n : ℕ, 2 ≤ n → OMA.S_arxiv_1908_11300.HasGDL (List.replicate n 3)) →
  (∀ n : ℕ, 1 ≤ n → OMA.S_arxiv_1908_11300.HasGDL (4 :: List.replicate n 3)) →
  ∀ (c4 : Bool) (t3 : ℕ) (odd5 : List ℕ),
    (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) → 4 ≤ t3 + odd5.length → 1 ≤ odd5.length →
    (odd5.length % 12 = 0 ∨ odd5.length % 12 = 2 ∨ odd5.length % 12 = 5 ∨ odd5.length % 12 = 7 ∨ odd5.length % 12 = 9 ∨ odd5.length % 12 = 11) →
    ¬ (let p := (if c4 then [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
              else [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)]).getD ((t3 + odd5.length) % 12) (74, 36)
    p.1 ≤ t3 + odd5.length ∧ odd5.length + p.2 ≤ t3) →
    ¬ (c4 = false ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32) →
    OMA.S_arxiv_1908_11300.HasGDL
      (if c4 then 4 :: (List.replicate t3 3 ++ odd5) else List.replicate t3 3 ++ odd5)

def H4 : Prop :=
  (∀ n : ℕ, 2 ≤ n → OMA.S_arxiv_1908_11300.HasGDL (List.replicate n 3)) →
  (∀ n : ℕ, 1 ≤ n → OMA.S_arxiv_1908_11300.HasGDL (4 :: List.replicate n 3)) →
  ∀ (c4 : Bool) (t3 : ℕ) (odd5 : List ℕ),
    (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) → 4 ≤ t3 + odd5.length → 1 ≤ odd5.length →
    (odd5.length % 12 = 1 ∨ odd5.length % 12 = 3 ∨ odd5.length % 12 = 4 ∨ odd5.length % 12 = 6 ∨ odd5.length % 12 = 8 ∨ odd5.length % 12 = 10) →
    ¬ (let p := (if c4 then [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
              else [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)]).getD ((t3 + odd5.length) % 12) (74, 36)
    p.1 ≤ t3 + odd5.length ∧ odd5.length + p.2 ≤ t3) →
    ¬ (c4 = false ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32) →
    OMA.S_arxiv_1908_11300.HasGDL
      (if c4 then 4 :: (List.replicate t3 3 ++ odd5) else List.replicate t3 3 ++ odd5)

section

open OMA.S_arxiv_1908_11300

private lemma card_vert_eq_sum (ks : List ℕ) :
    Fintype.card (Vert ks) = ks.sum := by
  simp [Vert, Fintype.card_sigma, Fin.sum_univ_def]

/-- Equivalent GDL predicate using `Fin ks.sum` directly. -/
private def HasCycleGDL (ks : List ℕ) : Prop :=
  ∃ f : Vert ks ≃ Fin ks.sum,
    Function.Injective fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)

private lemma hasCycleGDL_iff_hasGDL (ks : List ℕ) : HasCycleGDL ks ↔ HasGDL ks := by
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
private lemma vertEquivOfPerm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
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

private lemma hasCycleGDL_of_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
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

private lemma not_hasCycleGDL_3 : ¬ HasCycleGDL [3] := by
  rintro ⟨f, hf⟩
  let v0 : Vert [3] := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let v1 : Vert [3] := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let v2 : Vert [3] := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
  have hn0 : next v0 = v1 := rfl
  have hn1 : next v1 = v2 := rfl
  have hn2 : next v2 = v0 := rfl
  have h01 : (f v0 : ℕ) ≠ (f v1 : ℕ) := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have h02 : (f v0 : ℕ) ≠ (f v2 : ℕ) := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have h12 : (f v1 : ℕ) ≠ (f v2 : ℕ) := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have hd01 : ((f v1 : ℕ) : ℤ) - (f v0 : ℕ) ≠ ((f v2 : ℕ) : ℤ) - (f v1 : ℕ) := by
    intro h; exact absurd (@hf v0 v1 (by simpa [hn0, hn1] using h)) (by decide)
  have hd02 : ((f v1 : ℕ) : ℤ) - (f v0 : ℕ) ≠ ((f v0 : ℕ) : ℤ) - (f v2 : ℕ) := by
    intro h; exact absurd (@hf v0 v2 (by simpa [hn0, hn2] using h)) (by decide)
  have hd12 : ((f v2 : ℕ) : ℤ) - (f v1 : ℕ) ≠ ((f v0 : ℕ) : ℤ) - (f v2 : ℕ) := by
    intro h; exact absurd (@hf v1 v2 (by simpa [hn1, hn2] using h)) (by decide)
  have b0 := (f v0).2; have b1 := (f v1).2; have b2 := (f v2).2
  simp only [List.sum_cons, List.sum_nil, add_zero] at b0 b1 b2
  omega

private lemma not_hasCycleGDL_2_3 : ¬ HasCycleGDL [2, 3] := by
  rintro ⟨f, hf⟩
  let u0 : Vert [2, 3] := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let u1 : Vert [2, 3] := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let v0 : Vert [2, 3] := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  let v1 : Vert [2, 3] := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  let v2 : Vert [2, 3] := ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩
  have hnu0 : next u0 = u1 := rfl
  have hnu1 : next u1 = u0 := rfl
  have hnv0 : next v0 = v1 := rfl
  have hnv1 : next v1 = v2 := rfl
  have hnv2 : next v2 = v0 := rfl
  have ne_f : ∀ a b : Vert [2, 3], a ≠ b → (f a : ℕ) ≠ (f b : ℕ) :=
    fun a b hab => Fin.val_ne_of_ne (f.injective.ne hab)
  have ne_d : ∀ a b : Vert [2, 3], a ≠ b →
      ((f (next a) : ℕ) : ℤ) - (f a : ℕ) ≠ ((f (next b) : ℕ) : ℤ) - (f b : ℕ) :=
    fun a b hab h => hab (hf h)
  have bu0 := (f u0).2; have bu1 := (f u1).2
  have bv0 := (f v0).2; have bv1 := (f v1).2; have bv2 := (f v2).2
  simp only [List.sum_cons, List.sum_nil, add_zero] at bu0 bu1 bv0 bv1 bv2
  have f01 := ne_f u0 u1 (by decide); have f02 := ne_f u0 v0 (by decide)
  have f03 := ne_f u0 v1 (by decide); have f04 := ne_f u0 v2 (by decide)
  have f12 := ne_f u1 v0 (by decide); have f13 := ne_f u1 v1 (by decide)
  have f14 := ne_f u1 v2 (by decide); have f23 := ne_f v0 v1 (by decide)
  have f24 := ne_f v0 v2 (by decide); have f34 := ne_f v1 v2 (by decide)
  have d01 := ne_d u0 u1 (by decide); have d02 := ne_d u0 v0 (by decide)
  have d03 := ne_d u0 v1 (by decide); have d04 := ne_d u0 v2 (by decide)
  have d12 := ne_d u1 v0 (by decide); have d13 := ne_d u1 v1 (by decide)
  have d14 := ne_d u1 v2 (by decide); have d23 := ne_d v0 v1 (by decide)
  have d24 := ne_d v0 v2 (by decide); have d34 := ne_d v1 v2 (by decide)
  rw [hnu0, hnu1] at d01; rw [hnu0, hnv0] at d02; rw [hnu0, hnv1] at d03; rw [hnu0, hnv2] at d04
  rw [hnu1, hnv0] at d12; rw [hnu1, hnv1] at d13; rw [hnu1, hnv2] at d14
  rw [hnv0, hnv1] at d23; rw [hnv0, hnv2] at d24; rw [hnv1, hnv2] at d34
  omega

/-! ### State U(k), Dual State U'(k), and Reverse-Mirror Duality -/

/-- State U(k): the last `k` cycles (`ks_act`) are active, with cycle `i` starting `i → M - 2 - i`. -/
private def HasStateU (ks_free ks_act : List ℕ) : Prop :=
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
private def HasDualStateU (ks_free ks_act : List ℕ) : Prop :=
  ∃ (h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i])
    (f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum),
    Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
    ∀ i : Fin ks_act.length,
      let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
      have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
        simpa [idx, List.getElem_append_right] using h2 i
      (f ⟨idx, ⟨0, by omega⟩⟩ : ℕ) = i.1 + 1 ∧
      (f ⟨idx, ⟨1, by omega⟩⟩ : ℕ) = (ks_free ++ ks_act).sum - 1 - i.1

private def revRot (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : Fin n :=
  if h0 : j.1 = 0 then ⟨1, by omega⟩
  else if h1 : j.1 = 1 then ⟨0, by omega⟩
  else ⟨n + 1 - j.1, by omega⟩

private lemma revRot_involutive (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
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

private lemma finRotate_val_eq (n : ℕ) (x : Fin n) :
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

private lemma finRotate_revRot (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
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
private lemma hasStateU_of_dual {ks_free ks_act : List ℕ}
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

private def checkCycleArcs (M first cur : ℕ) (rest : List ℕ) (vm dm : ℕ) : Option (ℕ × ℕ) :=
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

private def checkAllCycles (M : ℕ) (cs : List (List ℕ)) (vm dm : ℕ) : Bool :=
  match cs with
  | [] => true
  | [] :: _ => false
  | (h :: t) :: rest =>
    match checkCycleArcs M h h t vm dm with
    | none => false
    | some (vm', dm') => checkAllCycles M rest vm' dm'

private def verifyTableBool (M : ℕ) (cs : List (List ℕ)) : Bool :=
  (cs.map List.length).sum == M && checkAllCycles M cs 0 0

private def checkStateUBool (M k : ℕ) (cs : List (List ℕ)) : Bool :=
  let act := cs.drop (cs.length - k)
  k ≤ cs.length &&
  (List.range k).all fun i =>
    match act[i]? with
    | some (a :: b :: _) => a == i && b == M - 2 - i
    | _ => false

private def verifyTableUBool (M k : ℕ) (cs : List (List ℕ)) : Bool :=
  verifyTableBool M cs && checkStateUBool M k cs

private lemma testBit_or_shiftLeft (m a b : ℕ) :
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

private def cycleArcPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | h :: t => go h h t
where
  go (first cur : ℕ) : List ℕ → List (ℕ × ℕ)
    | [] => [(cur, first)]
    | nxt :: tl => (cur, nxt) :: go first nxt tl

private lemma checkCycleArcs_sound (M first cur : ℕ) (rest : List ℕ) (vm dm vm' dm' : ℕ)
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

private lemma checkAllCycles_sound (M : ℕ) (cs : List (List ℕ)) (vm dm : ℕ)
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

private lemma cycleArcPairs_go_length (first cur : ℕ) (rest : List ℕ) :
    (cycleArcPairs.go first cur rest).length = rest.length + 1 := by
  induction rest generalizing cur with
  | nil => rfl
  | cons nxt tl ih => simp [cycleArcPairs.go, ih]

private lemma cycleArcPairs_length (c : List ℕ) :
    (cycleArcPairs c).length = c.length := by
  cases c with
  | nil => rfl
  | cons h t => simp [cycleArcPairs, cycleArcPairs_go_length]

private lemma cycleArcPairs_go_getElem (first cur : ℕ) (rest : List ℕ) (j : ℕ) (hj : j < rest.length + 1) :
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

private lemma cycleArcPairs_getElem (cyc : List ℕ) (j : ℕ) (hj : j < cyc.length) :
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
private lemma gdl_of_verifyTableBool (M : ℕ) (cs : List (List ℕ))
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

private lemma hasCycleGDL_of_verifyTableBool (ks : List ℕ) (cs : List (List ℕ))
    (hlen : cs.map List.length = ks) (hok : verifyTableBool ks.sum cs = true) :
    HasCycleGDL ks := by
  subst hlen
  rcases gdl_of_verifyTableBool (cs.map List.length).sum cs hok with ⟨_, f, hf, _⟩
  exact ⟨f, hf⟩

private lemma hasStateU_of_verifyTableUBool (ks_free ks_act : List ℕ) (cs : List (List ℕ))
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

private lemma getElem_cons_zero_of_eq {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < (a :: l).length) (h0 : i = 0) : (a :: l)[i]'hi = a := by
  subst h0; rfl

private lemma getElem_cons_succ_of_ne {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < (a :: l).length) (h0 : i ≠ 0) :
    (a :: l)[i]'hi = l[i - 1]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ n => rfl

private lemma getElem_cons2_of_ge2 {α : Type*} (a b : α) (l : List α) (i : ℕ)
    (hi : i < (a :: b :: l).length) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (a :: b :: l)[i]'hi = l[i - 2]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => rfl

private lemma getElem_cons2_of_eq1 {α : Type*} (a b : α) (l : List α) (i : ℕ)
    (hi : i < (a :: b :: l).length) (h1 : i = 1) :
    (a :: b :: l)[i]'hi = b := by
  subst h1; rfl

private lemma vert_ext {ks : List ℕ} {a b : Vert ks} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) :
    a = b := by
  rcases a with ⟨⟨c₁, hc₁⟩, ⟨p₁, hp₁⟩⟩
  rcases b with ⟨⟨c₂, hc₂⟩, ⟨p₂, hp₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2; rfl

private lemma list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma list_sum_map_add_const (l : List ℕ) (c : ℕ) :
    (l.map (· + c)).sum = l.sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma dropWhile_head_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (z : α) (tl : List α), l.dropWhile p = z :: tl → p z = false := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a as ih =>
    intro z tl h
    simp only [List.dropWhile_cons] at h
    cases hp : p a
    · simp only [hp] at h; cases h; exact hp
    · simp only [hp] at h; exact ih z tl h

private lemma length_takeWhile_le_self {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  simp only [List.length_append] at h; omega

private lemma hasStateU_toGDL {ks_free ks_act : List ℕ} (hU : HasStateU ks_free ks_act) :
    HasCycleGDL (ks_free ++ ks_act) := by
  rcases hU with ⟨_, f, hf, _⟩
  exact ⟨f, hf⟩

-- ============================================================================
-- 2.1. Theorem U: Freeze tail + Single Layer + Full Lengthening Induction
-- ============================================================================

/-- Move the rightmost active cycles `ks_z` to `ks_free` without relabeling any vertex. -/
private lemma hasStateU_freeze_right {ks_free ks_q ks_z : List ℕ}
    (hU : HasStateU ks_free (ks_q ++ ks_z)) :
    HasStateU (ks_free ++ ks_z) ks_q := by
  rcases hU with ⟨h2, f, hf_inj, hact⟩
  have h2q : ∀ i : Fin ks_q.length, 2 ≤ ks_q[i] := fun i => by
    have h := h2 ⟨i.1, by simp; omega⟩
    simp only [Fin.getElem_fin, List.getElem_append_left i.2] at h ⊢
    exact h
  have hsum : ((ks_free ++ ks_z) ++ ks_q).sum = (ks_free ++ (ks_q ++ ks_z)).sum := by
    simp; omega
  let nf := ks_free.length
  let nq := ks_q.length
  let nz := ks_z.length
  let idxVal : ℕ → ℕ := fun c =>
    if c < nf then c else if c < nf + nz then c + nq else c - nz
  have hidx_lt : ∀ c < ((ks_free ++ ks_z) ++ ks_q).length,
      idxVal c < (ks_free ++ (ks_q ++ ks_z)).length := by
    intro c hc
    simp only [List.length_append] at hc ⊢
    dsimp only [idxVal]; split_ifs <;> omega
  let idxMap : Fin ((ks_free ++ ks_z) ++ ks_q).length → Fin (ks_free ++ (ks_q ++ ks_z)).length :=
    fun c => ⟨idxVal c.1, hidx_lt c.1 c.2⟩
  have hlen_eq : ∀ c : Fin ((ks_free ++ ks_z) ++ ks_q).length,
      ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 =
      (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) := by
    intro c
    have hc := c.2
    simp only [List.length_append] at hc
    by_cases h1 : c.1 < nf
    · have hval : idxVal c.1 = c.1 := by dsimp only [idxVal]; rw [if_pos h1]
      have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_free[c.1]'h1 := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) = ks_free[c.1]'h1 := by
        have hlt1 : c.1 < (ks_free ++ (ks_q ++ ks_z)).length := by simp; omega
        rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval, List.getElem_append_left h1]
      exact hl.trans hr.symm
    · by_cases h2c : c.1 < nf + nz
      · have hval : idxVal c.1 = c.1 + nq := by dsimp only [idxVal]; rw [if_neg h1, if_pos h2c]
        have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_z[c.1 - nf]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by omega)]
        have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) =
            ks_z[c.1 - nf]'(by omega) := by
          have hlt1 : c.1 + nq < (ks_free ++ (ks_q ++ ks_z)).length := by
            simp only [List.length_append]; dsimp only [nf, nq, nz] at *; omega
          have hge1 : ks_free.length ≤ c.1 + nq := by dsimp only [nf, nq] at *; omega
          have hge2 : ks_q.length ≤ c.1 + nq - ks_free.length := by dsimp only [nf, nq] at *; omega
          rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1, List.getElem_append_right hge2]
          exact list_getElem_eq_of_eq ks_z _ _ (by dsimp only [nf, nq]; omega)
        exact hl.trans hr.symm
      · have hval : idxVal c.1 = c.1 - nz := by dsimp only [idxVal]; rw [if_neg h1, if_neg h2c]
        have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_q[c.1 - (nf + nz)]'(by omega) := by
          have hge : (ks_free ++ ks_z).length ≤ c.1 := by
            simp only [List.length_append]; dsimp only [nf, nz] at *; omega
          rw [List.getElem_append_right hge]
          exact list_getElem_eq_of_eq ks_q _ _ (by simp only [List.length_append, nf, nz])
        have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) =
            ks_q[c.1 - (nf + nz)]'(by omega) := by
          have hlt1 : c.1 - nz < (ks_free ++ (ks_q ++ ks_z)).length := by
            simp only [List.length_append]; dsimp only [nf, nq, nz] at *; omega
          have hge1 : ks_free.length ≤ c.1 - nz := by dsimp only [nf, nz] at *; omega
          have hlt2 : c.1 - nz - ks_free.length < ks_q.length := by dsimp only [nf, nq, nz] at *; omega
          rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1, List.getElem_append_left hlt2]
          exact list_getElem_eq_of_eq ks_q _ _ (by dsimp only [nf, nz]; omega)
        exact hl.trans hr.symm
  let vmap : Vert ((ks_free ++ ks_z) ++ ks_q) → Vert (ks_free ++ (ks_q ++ ks_z)) :=
    fun v => ⟨idxMap v.1, ⟨v.2.1, by
      have hv2 := v.2.2
      simp only [Fin.getElem_fin] at hv2 ⊢
      dsimp only [idxMap]
      rw [← hlen_eq v.1]; exact hv2⟩⟩
  have hvmap_inj : Function.Injective vmap := by
    intro v₁ v₂ heq
    have h1 : idxVal v₁.1.1 = idxVal v₂.1.1 :=
      congrArg (fun x : Vert (ks_free ++ (ks_q ++ ks_z)) => x.1.1) heq
    have h2v : v₁.2.1 = v₂.2.1 :=
      congrArg (fun x : Vert (ks_free ++ (ks_q ++ ks_z)) => x.2.1) heq
    have hc1 := v₁.1.2; have hc2 := v₂.1.2
    simp only [List.length_append] at hc1 hc2
    dsimp only [idxVal] at h1
    have h1eq : v₁.1.1 = v₂.1.1 := by split_ifs at h1 <;> omega
    exact vert_ext h1eq h2v
  have hvmap_next : ∀ v, vmap (next v) = next (vmap v) := by
    intro v
    refine vert_ext (a := vmap (next v)) (b := next (vmap v)) rfl ?_
    dsimp only [vmap, next]
    simp only [finRotate_val_eq, Fin.getElem_fin, idxMap]
    by_cases hlt : v.2.1 + 1 < ((ks_free ++ ks_z) ++ ks_q)[v.1.1]'v.1.2
    · rw [if_pos hlt, if_pos (by rw [← hlen_eq v.1]; exact hlt)]
    · rw [if_neg hlt, if_neg (by rw [← hlen_eq v.1]; exact hlt)]
  have hcard : Fintype.card (Vert ((ks_free ++ ks_z) ++ ks_q)) =
      Fintype.card (Vert (ks_free ++ (ks_q ++ ks_z))) := by
    rw [card_vert_eq_sum, card_vert_eq_sum, hsum]
  let eVert : Vert ((ks_free ++ ks_z) ++ ks_q) ≃ Vert (ks_free ++ (ks_q ++ ks_z)) :=
    Equiv.ofBijective vmap ((Fintype.bijective_iff_injective_and_card vmap).mpr ⟨hvmap_inj, hcard⟩)
  let f' : Vert ((ks_free ++ ks_z) ++ ks_q) ≃ Fin ((ks_free ++ ks_z) ++ ks_q).sum :=
    eVert.trans (f.trans (finCongr hsum.symm))
  refine ⟨h2q, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : ((f (next (vmap v₁)) : ℕ) : ℤ) - (f (vmap v₁) : ℕ) =
                  ((f (next (vmap v₂)) : ℕ) : ℤ) - (f (vmap v₂) : ℕ) := by
      simp only [f', Equiv.trans_apply, eVert, Equiv.ofBijective_apply, finCongr_apply,
        Fin.val_cast, hvmap_next] at hdiff
      exact hdiff
    exact hvmap_inj (hf_inj hdiff')
  · intro i
    have hact_i := hact ⟨i.1, by simp; omega⟩
    let cnew : Fin ((ks_free ++ ks_z) ++ ks_q).length := ⟨(ks_free ++ ks_z).length + i.1, by simp; omega⟩
    let cold : Fin (ks_free ++ (ks_q ++ ks_z)).length := ⟨ks_free.length + i.1, by simp; omega⟩
    have hidx_val : idxVal cnew.1 = cold.1 := by
      dsimp only [idxVal, cnew, cold]
      have hn1 : ¬ ((ks_free ++ ks_z).length + i.1 < nf) := by simp only [List.length_append, nf]; omega
      have hn2 : ¬ ((ks_free ++ ks_z).length + i.1 < nf + nz) := by simp only [List.length_append]; omega
      rw [if_neg hn1, if_neg hn2]
      simp only [List.length_append, nz]; omega
    have h2_cnew : 2 ≤ ((ks_free ++ ks_z) ++ ks_q)[cnew] := by
      have hi := h2q i
      simp only [Fin.getElem_fin, cnew, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have h2_cold : 2 ≤ (ks_free ++ (ks_q ++ ks_z))[cold] := by
      have hi := h2 ⟨i.1, by simp; omega⟩
      simp only [Fin.getElem_fin, cold, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have hvm0 : vmap ⟨cnew, ⟨0, by omega⟩⟩ = ⟨cold, ⟨0, by omega⟩⟩ :=
      vert_ext hidx_val rfl
    have hvm1 : vmap ⟨cnew, ⟨1, by omega⟩⟩ = ⟨cold, ⟨1, by omega⟩⟩ :=
      vert_ext hidx_val rfl
    constructor
    · change (f (vmap ⟨cnew, ⟨0, _⟩⟩) : ℕ) = i.1
      rw [hvm0]
      exact hact_i.1
    · change (f (vmap ⟨cnew, ⟨1, _⟩⟩) : ℕ) = ((ks_free ++ ks_z) ++ ks_q).sum - 2 - i.1
      rw [hvm1, hsum]
      exact hact_i.2

private lemma theorem_u_none_inj
    (M K nf nm nq c1 p1 L1 c2 p2 L2 g : ℕ)
    (hK : K = nm + 2 * nq) (hM : 2 * (nq + nm) ≤ M)
    (ha : (∃ j < nm, c1 = nf + j ∧ p1 = 1 ∧ g = M + K + (nm - 1 - j)) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 2 ∧ g = 2 * nq + j) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 0 ∧ g = i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 1 ∧ g = M + 2 * K - 2 - i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 2 ∧ g = nq + i) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 1 = L1 ∧ g = M + 2 * K - 1) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 1 = L1 ∧ g = M + K + nm + (nq - 1 - i)))
    (hb : (∃ j < nm, c2 = nf + j ∧ p2 = 1 ∧ g = M + K + (nm - 1 - j)) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 2 ∧ g = 2 * nq + j) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 0 ∧ g = i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 1 ∧ g = M + 2 * K - 2 - i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 2 ∧ g = nq + i) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 1 = L2 ∧ g = M + 2 * K - 1) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 1 = L2 ∧ g = M + K + nm + (nq - 1 - i))) :
    c1 = c2 ∧ (p1 = p2 ∨ (p1 + 1 = L1 ∧ p2 + 1 = L2)) := by
  rcases ha with ⟨j1, hj1, hc1, hp1, hg1⟩ | ⟨j1, hj1, hc1, hp1, hg1⟩ |
    ⟨i1, hi1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hc1, hp1, hg1⟩ |
    ⟨hnq1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hg1⟩ <;>
  rcases hb with ⟨j2, hj2, hc2, hp2, hg2⟩ | ⟨j2, hj2, hc2, hp2, hg2⟩ |
    ⟨i2, hi2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hc2, hp2, hg2⟩ |
    ⟨hnq2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hg2⟩ <;> omega

private lemma theorem_u_arc_inj
    (M K k nf nm nq c1 p1 L1 c2 p2 L2 : ℕ) (d : ℤ)
    (hk : k = nq + nm) (hK : K = nm + 2 * nq) (hM : 2 * k ≤ M)
    (ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 0 ∧ d = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 1 ∧ d = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 2 ∧ d = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 0 ∧ d = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 1 ∧ d = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 2 ∧ d = (M : ℤ) + K - 2 - nq - 2 * i) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 2 = L1 ∧ d = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 2 = L1 ∧ d = (M : ℤ) + K - 1) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 1 = L1 ∧ d = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 1 = L1 ∧ d = -((M : ℤ) + 2 * K - 1)))
    (hb : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 0 ∧ d = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 1 ∧ d = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 2 ∧ d = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 0 ∧ d = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 1 ∧ d = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 2 ∧ d = (M : ℤ) + K - 2 - nq - 2 * i) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 2 = L2 ∧ d = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 2 = L2 ∧ d = (M : ℤ) + K - 1) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 1 = L2 ∧ d = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 1 = L2 ∧ d = -((M : ℤ) + 2 * K - 1))) :
    (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
    (c1 = c2 ∧ (p1 = p2 ∨ (p1 + 2 = L1 ∧ p2 + 2 = L2) ∨ (p1 + 1 = L1 ∧ p2 + 1 = L2))) := by
  rcases ha with ⟨a1, b1, ha1, hb1, hge1, hd1⟩ | ⟨j1, hj1, hc1, hp1, hd1⟩ |
      ⟨j1, hj1, hc1, hp1, hd1⟩ | ⟨j1, hj1, hc1, hp1, hd1⟩ |
      ⟨i1, hi1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hc1, hp1, hd1⟩ |
      ⟨i1, hi1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hd1⟩ |
      ⟨hnq1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hd1⟩ |
      ⟨hnq1, hc1, hp1, hd1⟩
  · exact Or.inl ⟨a1, b1, ha1, hb1, hge1, hd1⟩
  all_goals
    rcases hb with ⟨a2, b2, ha2, hb2, hge2, hd2⟩ | ⟨j2, hj2, hc2, hp2, hd2⟩ |
        ⟨j2, hj2, hc2, hp2, hd2⟩ | ⟨j2, hj2, hc2, hp2, hd2⟩ |
        ⟨i2, hi2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hc2, hp2, hd2⟩ |
        ⟨i2, hi2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hd2⟩ |
        ⟨hnq2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hd2⟩ |
        ⟨hnq2, hc2, hp2, hd2⟩
    · exact Or.inl ⟨a2, b2, ha2, hb2, hge2, hd2⟩
    all_goals omega

set_option maxHeartbeats 800000 in
/-- **Theorem U (Single Layer):**
Given `HasStateU ks_free (ks_q ++ ks_m)`, lengthen every cycle in `ks_m` by `+2`
(freezing it into `ks_free`) and every cycle in `ks_q` by `+4` (preserving exact `HasStateU`!). -/
private lemma theorem_u_layer {ks_free ks_q ks_m : List ℕ}
    (hU : HasStateU ks_free (ks_q ++ ks_m)) :
    HasStateU (ks_free ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) := by
  rcases hU with ⟨h2, f, hf_inj, hact⟩
  let nf := ks_free.length
  let nq := ks_q.length
  let nm := ks_m.length
  let k := nq + nm
  let K := nm + 2 * nq
  let M := (ks_free ++ (ks_q ++ ks_m)).sum
  let ks' := (ks_free ++ ks_m.map (· + 2)) ++ ks_q.map (· + 4)
  have hM' : ks'.sum = M + 2 * K := by
    have hm_sum : (ks_m.map (· + 2)).sum = ks_m.sum + 2 * nm := list_sum_map_add_const ks_m 2
    have hq_sum : (ks_q.map (· + 4)).sum = ks_q.sum + 4 * nq := list_sum_map_add_const ks_q 4
    simp only [ks', M, K, List.sum_append, hm_sum, hq_sum]
    omega
  have h2q : ∀ i : Fin (ks_q.map (· + 4)).length, 2 ≤ (ks_q.map (· + 4))[i] := by
    intro i; simp
  have h2_q : ∀ i (hi : i < nq), 2 ≤ ks_q[i]'hi := fun i hi => by
    have h := h2 ⟨i, by simp; omega⟩
    simp only [Fin.getElem_fin, List.getElem_append_left hi] at h
    exact h
  have h2_m : ∀ j (hj : j < nm), 2 ≤ ks_m[j]'hj := fun j hj => by
    have h := h2 ⟨nq + j, by simp [nq]; omega⟩
    simp only [Fin.getElem_fin, nq, List.getElem_append_right (Nat.le_add_right ks_q.length j),
      Nat.add_sub_cancel_left] at h
    exact h
  have h2k_le_M : 2 * k ≤ M := by
    have hact_sum : 2 * (ks_q ++ ks_m).length ≤ (ks_q ++ ks_m).sum := by
      have : ∀ (l : List ℕ), (∀ i : Fin l.length, 2 ≤ l[i]) → 2 * l.length ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have h0 : 2 ≤ a := hl ⟨0, by simp⟩
          have htl : ∀ i : Fin tl.length, 2 ≤ tl[i] := fun i => hl ⟨i.1 + 1, by simp⟩
          have := ih htl
          simp at this ⊢; omega
      exact this (ks_q ++ ks_m) h2
    simp only [M, k, nq, nm, List.sum_append, List.length_append] at hact_sum ⊢
    omega
  have hks'_b0 : ∀ (c : Fin ks'.length) (h1 : c.1 < nf),
      ks'[c] = ks_free[c.1]'h1 := fun c h1 => by
    have hlt1 : c.1 < (ks_free ++ ks_m.map (· + 2)).length := by simp; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_left hlt1, List.getElem_append_left h1]
  have hks'_b1 : ∀ (c : Fin ks'.length) (h1 : ¬ c.1 < nf) (h2c : c.1 < nf + nm),
      ks'[c] = ks_m[c.1 - nf]'(by omega) + 2 := fun c h1 h2c => by
    have hlt1 : c.1 < (ks_free ++ ks_m.map (· + 2)).length := by simp; omega
    have hge1 : ks_free.length ≤ c.1 := by dsimp only [nf] at h1; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_left hlt1, List.getElem_append_right hge1, List.getElem_map]
  have hks'_b2 : ∀ (c : Fin ks'.length) (h2c : ¬ c.1 < nf + nm),
      ks'[c] = ks_q[c.1 - (nf + nm)]'(by have := c.2; simp [ks'] at this; omega) + 4 := by
    intro c h2c
    have hge1 : (ks_free ++ ks_m.map (· + 2)).length ≤ c.1 := by
      simp only [List.length_append, List.length_map]; dsimp only [nf, nm] at *; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_right hge1, List.getElem_map]
    congr 1
    exact list_getElem_eq_of_eq ks_q _ _ (by simp only [List.length_append, List.length_map]; dsimp only [nf, nm])
  have hold_b0 : ∀ (c : ℕ) (h1 : c < nf),
      (ks_free ++ (ks_q ++ ks_m))[c]'(by simp; omega) = ks_free[c]'h1 := fun c h1 =>
    List.getElem_append_left h1
  have hold_bm : ∀ (j : ℕ) (hj : j < nm),
      (ks_free ++ (ks_q ++ ks_m))[nf + (nq + j)]'(by simp [nf, nq]; omega) = ks_m[j]'hj := fun j hj => by
    rw [List.getElem_append_right (Nat.le_add_right ks_free.length _)]
    have hge2 : ks_q.length ≤ nf + (nq + j) - ks_free.length := by dsimp only [nf, nq]; omega
    rw [List.getElem_append_right hge2]
    exact list_getElem_eq_of_eq ks_m _ _ (by dsimp only [nf, nq]; omega)
  have hold_bq : ∀ (i : ℕ) (hi : i < nq),
      (ks_free ++ (ks_q ++ ks_m))[nf + i]'(by simp [nf]; omega) = ks_q[i]'hi := fun i hi => by
    rw [List.getElem_append_right (Nat.le_add_right ks_free.length i)]
    have hlt2 : nf + i - ks_free.length < ks_q.length := by dsimp only [nf]; omega
    rw [List.getElem_append_left hlt2]
    exact list_getElem_eq_of_eq ks_q _ _ (by dsimp only [nf]; omega)
  have hact_old : ∀ (i : ℕ) (hi : i < k),
      ∃ (hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length)
        (hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc),
        (f ⟨⟨nf + i, hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ : ℕ) = i ∧
        (f ⟨⟨nf + i, hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ : ℕ) = M - 2 - i := by
    intro i hi
    have hi' : i < (ks_q ++ ks_m).length := by simp [k, nq, nm] at hi ⊢; exact hi
    have hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf]; omega
    have hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc := by
      have h := h2 ⟨i, hi'⟩
      simp only [Fin.getElem_fin] at h
      rw [List.getElem_append_right (Nat.le_add_right ks_free.length i)]
      rwa [list_getElem_eq_of_eq (ks_q ++ ks_m) _ hi' (by simp)]
    have ha := hact ⟨i, hi'⟩
    exact ⟨hc, hL, ha.1, ha.2⟩
  have hlt_k_eq : ∀ v : Vert (ks_free ++ (ks_q ++ ks_m)), (f v : ℕ) < k →
      ∃ (hc : nf + (f v : ℕ) < (ks_free ++ (ks_q ++ ks_m)).length)
        (hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + (f v : ℕ)]'hc),
        v = ⟨⟨nf + (f v : ℕ), hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
    intro v hv
    rcases hact_old (f v : ℕ) hv with ⟨hc, hL, h0, _⟩
    refine ⟨hc, hL, ?_⟩
    apply f.injective
    ext; exact h0.symm
  let oldVert_of : Vert ks' → Option (Vert (ks_free ++ (ks_q ++ ks_m))) := fun v =>
    if h1 : v.1.1 < nf then
      some ⟨⟨v.1.1, by simp; omega⟩,
        ⟨v.2.1, by
          have hv2 := v.2.2
          have ha := hks'_b0 v.1 h1
          have hb := hold_b0 v.1.1 h1
          simp only [Fin.getElem_fin] at ha hv2 ⊢; omega⟩⟩
    else if h2c : v.1.1 < nf + nm then
      let j := v.1.1 - nf
      have hj : j < nm := by omega
      have hLm := h2_m j hj
      have ha := hks'_b1 v.1 h1 h2c
      have hb := hold_bm j hj
      if v.2.1 = 0 then
        some ⟨⟨nf + (nq + j), by simp [nf, nq]; omega⟩,
          ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩
      else if 3 ≤ v.2.1 then
        some ⟨⟨nf + (nq + j), by simp [nf, nq]; omega⟩,
          ⟨v.2.1 - 2, by have hv2 : v.2.1 < ks'[v.1] := v.2.2; simp only [Fin.getElem_fin]; rw [hb]; dsimp only [j] at *; omega⟩⟩
      else none
    else
      let i := v.1.1 - (nf + nm)
      have hi : i < nq := by have := v.1.2; simp [ks'] at this; omega
      have hLq := h2_q i hi
      have ha := hks'_b2 v.1 h2c
      have hb := hold_bq i hi
      if hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] then
        some ⟨⟨nf + i, by simp [nf]; omega⟩,
          ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; rw [hb]; dsimp only [i] at *; omega⟩⟩
      else if v.2.1 + 2 = ks'[v.1] then
        some ⟨⟨nf + i, by simp [nf]; omega⟩,
          ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩
      else none
  let gVal : Vert ks' → ℕ := fun v =>
    match oldVert_of v with
    | some u => (f u : ℕ) + K
    | none =>
      if v.1.1 < nf + nm then
        let j := v.1.1 - nf
        if v.2.1 = 1 then M + K + (nm - 1 - j)
        else 2 * nq + j
      else
        let i := v.1.1 - (nf + nm)
        if v.2.1 = 0 then i
        else if v.2.1 = 1 then M + 2 * K - 2 - i
        else if v.2.1 = 2 then nq + i
        else if i = 0 then M + 2 * K - 1
        else M + K + nm + (nq - 1 - i)
  have hK_def : K = nm + 2 * nq := rfl
  have hk_def : k = nq + nm := rfl
  have hold_cases : ∀ v : Vert ks',
      (∃ u, oldVert_of v = some u ∧
        ((v.1.1 < nf ∧ u.1.1 = v.1.1 ∧ u.2.1 = v.2.1) ∨
         (nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ v.2.1 = 0 ∧ u.1.1 = nf + nq + (v.1.1 - nf) ∧ u.2.1 = 0) ∨
         (nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ 3 ≤ v.2.1 ∧ u.1.1 = nf + nq + (v.1.1 - nf) ∧ u.2.1 = v.2.1 - 2) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧ 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] ∧
           u.1.1 = nf + (v.1.1 - (nf + nm)) ∧ u.2.1 = v.2.1 - 2) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧ v.2.1 + 2 = ks'[v.1] ∧
           u.1.1 = nf + (v.1.1 - (nf + nm)) ∧ u.2.1 = 0))) ∨
      (oldVert_of v = none ∧
        ((nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ (v.2.1 = 1 ∨ v.2.1 = 2)) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧
           (v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 + 1 = ks'[v.1])))) := by
    intro v
    have hv1 := v.1.2; have hv2 := v.2.2
    simp only [ks', List.length_append, List.length_map] at hv1
    by_cases h1 : v.1.1 < nf
    · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_pos h1], Or.inl ⟨h1, rfl, rfl⟩⟩
    · by_cases h2c : v.1.1 < nf + nm
      · by_cases hp0 : v.2.1 = 0
        · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_pos hp0],
            Or.inr (Or.inl ⟨by omega, h2c, hp0, by dsimp only; omega, rfl⟩)⟩
        · by_cases hp3 : 3 ≤ v.2.1
          · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_pos hp3],
              Or.inr (Or.inr (Or.inl ⟨by omega, h2c, hp3, by dsimp only; omega, rfl⟩))⟩
          · right; refine ⟨by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg hp3],
              Or.inl ⟨by omega, h2c, by omega⟩⟩
      · have hv_hi : v.1.1 < nf + nm + nq := by dsimp only [nf, nm, nq]; omega
        by_cases hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1]
        · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_pos hp3],
            Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv_hi, hp3.1, hp3.2, rfl, rfl⟩)))⟩
        · by_cases hpL2 : v.2.1 + 2 = ks'[v.1]
          · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg hp3, if_pos hpL2],
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hv_hi, hpL2, rfl, rfl⟩)))⟩
          · right; refine ⟨by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg hp3, if_neg hpL2],
              Or.inr ⟨by omega, hv_hi, by omega⟩⟩
  have hgVal_lt : ∀ v : Vert ks', gVal v < M + 2 * K := by
    intro v; dsimp only [gVal]
    rcases hold_cases v with ⟨u, ho, _⟩ | ⟨ho, ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩⟩
    · rw [ho]; dsimp only; have hu : (f u : ℕ) < M := (f u).2; omega
    · rw [ho]; dsimp only; rw [if_pos hb]; split_ifs <;> omega
    · rw [ho]; dsimp only; rw [if_neg (by omega)]; split_ifs <;> omega
  have hold_inj : ∀ v₁ v₂ u, oldVert_of v₁ = some u → oldVert_of v₂ = some u → v₁ = v₂ := by
    intro v₁ v₂ u h₁ h₂
    rcases hold_cases v₁ with ⟨u₁, ho₁, hc₁⟩ | ⟨ho₁, _⟩
    · rcases hold_cases v₂ with ⟨u₂, ho₂, hc₂⟩ | ⟨ho₂, _⟩
      · have hu₁ : u₁ = u := Option.some.inj (ho₁.symm.trans h₁)
        have hu₂ : u₂ = u := Option.some.inj (ho₂.symm.trans h₂)
        subst hu₁; subst hu₂
        rcases hc₁ with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
        rcases hc₂ with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
        all_goals try omega
        all_goals
          have hceq : v₁.1.1 = v₂.1.1 := by omega
          have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by omega)
      · rw [ho₂] at h₂; cases h₂
    · rw [ho₁] at h₁; cases h₁
  have hnone_val : ∀ v : Vert ks', oldVert_of v = none →
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 1 ∧ gVal v = M + K + (nm - 1 - j)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 2 ∧ gVal v = 2 * nq + j) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 0 ∧ gVal v = i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 1 ∧ gVal v = M + 2 * K - 2 - i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 2 ∧ gVal v = nq + i) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 1 = ks'[v.1] ∧ gVal v = M + 2 * K - 1) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 1 = ks'[v.1] ∧
        gVal v = M + K + nm + (nq - 1 - i)) := by
    intro v hv
    rcases hold_cases v with ⟨_, ho, _⟩ | ⟨_, ⟨ha, hb, hp | hp⟩ | ⟨ha, hb, hp | hp | hp | hp⟩⟩
    · rw [ho] at hv; cases hv
    · left; refine ⟨v.1.1 - nf, by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_pos hb, if_pos hp]
    · right; left; refine ⟨v.1.1 - nf, by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_pos hb, if_neg (by omega)]
    · right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_pos hp]
    · right; right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_neg (by omega), if_pos hp]
    · right; right; right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp]
    · have hLq := h2_q (v.1.1 - (nf + nm)) (by omega)
      have hL := hks'_b2 v.1 (by omega)
      by_cases hi0 : v.1.1 - (nf + nm) = 0
      · right; right; right; right; right; left
        refine ⟨by omega, by omega, hp, ?_⟩
        dsimp only [gVal]
        rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi0]
      · right; right; right; right; right; right
        refine ⟨v.1.1 - (nf + nm), by omega, by omega, by omega, hp, ?_⟩
        dsimp only [gVal]
        rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi0]
  have hgVal_inj : Function.Injective gVal := by
    intro v₁ v₂ heq
    have hnone_range : ∀ v, oldVert_of v = none → gVal v < K ∨ M + K ≤ gVal v := by
      intro v hv
      rcases hnone_val v hv with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ |
        ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ |
        ⟨_, _, _, hg⟩ | ⟨_, _, _, _, _, hg⟩ <;> omega
    cases ho₁ : oldVert_of v₁ with
    | some u₁ =>
      cases ho₂ : oldVert_of v₂ with
      | some u₂ =>
        have hgv1 : gVal v₁ = (f u₁ : ℕ) + K := by dsimp only [gVal]; rw [ho₁]
        have hgv2 : gVal v₂ = (f u₂ : ℕ) + K := by dsimp only [gVal]; rw [ho₂]
        have hu : u₁ = u₂ := f.injective (by ext; omega)
        subst hu; exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      | none =>
        have hgv1 : gVal v₁ = (f u₁ : ℕ) + K := by dsimp only [gVal]; rw [ho₁]
        have hu1 : (f u₁ : ℕ) < M := (f u₁).2
        have hr := hnone_range v₂ ho₂
        omega
    | none =>
      cases ho₂ : oldVert_of v₂ with
      | some u₂ =>
        have hgv2 : gVal v₂ = (f u₂ : ℕ) + K := by dsimp only [gVal]; rw [ho₂]
        have hu2 : (f u₂ : ℕ) < M := (f u₂).2
        have hr := hnone_range v₁ ho₁
        omega
      | none =>
        have h1 := hnone_val v₁ ho₁
        have h2 := hnone_val v₂ ho₂
        have ⟨hceq, hpeq⟩ := theorem_u_none_inj M K nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          (gVal v₁) rfl h2k_le_M h1 (by rw [heq]; exact h2)
        have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
        exact vert_ext hceq (by rcases hpeq with h | ⟨h1p, h2p⟩ <;> omega)
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hM']; exact hgVal_lt v⟩
  have hgFin_inj : Function.Injective gFin := fun v₁ v₂ h => hgVal_inj (congrArg Fin.val h)
  have hcard' : Fintype.card (Vert ks') = Fintype.card (Fin ks'.sum) := by
    rw [card_vert_eq_sum, Fintype.card_fin]
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr ⟨hgFin_inj, hcard'⟩)
  have harc : ∀ v : Vert ks',
      (∃ u : Vert (ks_free ++ (ks_q ++ ks_m)),
        oldVert_of v = some u ∧ oldVert_of (next v) = some (next u) ∧
        k ≤ (f u : ℕ) ∧
        ((gVal (next v) : ℤ) - gVal v) = ((f (next u) : ℕ) : ℤ) - (f u : ℕ)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 0 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 1 ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 2 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 0 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 1 ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 2 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + K - 2 - nq - 2 * i) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 2 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 2 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + K - 1) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 1 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 1 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 2 * K - 1)) := by
    intro v
    have hv1 := v.1.2; have hv2 := v.2.2
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    have hnv1 : (next v).1 = v.1 := rfl
    have hnv_c : (next v).1.1 = v.1.1 := rfl
    have hL_nv : ks'[(next v).1] = ks'[v.1] := rfl
    simp only [ks', List.length_append, List.length_map] at hv1
    by_cases h1 : v.1.1 < nf
    · left
      have hc_old : v.1.1 < (ks_free ++ (ks_q ++ ks_m)).length := by simp; omega
      have hlen_eq : ks'[v.1] = (ks_free ++ (ks_q ++ ks_m))[v.1.1]'hc_old :=
        (hks'_b0 v.1 h1).trans (hold_b0 v.1.1 h1).symm
      let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
        ⟨⟨v.1.1, hc_old⟩, ⟨v.2.1, by simp only [Fin.getElem_fin]; omega⟩⟩
      have ho1 : oldVert_of v = some u := by
        dsimp only [oldVert_of, u]; rw [dif_pos h1]
      have ho2 : oldVert_of (next v) = some (next u) := by
        dsimp only [oldVert_of, u, next]; rw [dif_pos h1]
        congr 1
        refine vert_ext (a := _) (b := _) rfl ?_
        simp only [finRotate_val_eq, Fin.getElem_fin]
        by_cases hlt : v.2.1 + 1 < ks'[v.1]
        · rw [if_pos (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_pos (by rw [← hlen_eq]; exact hlt)]
        · rw [if_neg (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_neg (by rw [← hlen_eq]; exact hlt)]
      have hge : k ≤ (f u : ℕ) := by
        by_contra hlt; push Not at hlt
        rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
        have := congrArg (fun x : Vert _ => x.1.1) heq
        dsimp only [u] at this; omega
      refine ⟨u, ho1, ho2, hge, ?_⟩
      have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
      have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
      omega
    · by_cases h2c : v.1.1 < nf + nm
      · let j := v.1.1 - nf
        have hj : j < nm := by omega
        have hLm : 2 ≤ ks_m[j]'hj := h2_m j hj
        have hc : nf + (nq + j) < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf, nq]; omega
        have hL_ks' : ks'[v.1] = ks_m[j]'hj + 2 := hks'_b1 v.1 h1 h2c
        have hL_old : (ks_free ++ (ks_q ++ ks_m))[nf + (nq + j)]'hc = ks_m[j]'hj := hold_bm j hj
        rcases hact_old (nq + j) (by omega) with ⟨hc', hL', hf0, hf1⟩
        by_cases hp0 : v.2.1 = 0
        · right; left
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by omega)]; omega
          have ho1 : oldVert_of v = some ⟨⟨nf + (nq + j), hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
            dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_pos hp0]
          have ho2 : oldVert_of (next v) = none := by
            dsimp only [oldVert_of]
            rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
              if_neg (by omega), if_neg (by omega)]
          have hgv1 : gVal v = (nq + j) + K := by dsimp only [gVal]; rw [ho1]; dsimp only; exact congrArg (· + K) hf0
          have hgv2 : gVal (next v) = M + K + (nm - 1 - j) := by
            dsimp only [gVal]; rw [ho2]; dsimp only
            rw [if_pos (show (next v).1.1 < nf + nm from h2c), if_pos hnp]; rfl
          refine ⟨j, hj, by omega, hp0, ?_⟩; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; left
            have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by omega)]; omega
            have ho1 : oldVert_of v = none := by
              dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg (by omega)]
            have ho2 : oldVert_of (next v) = none := by
              dsimp only [oldVert_of]
              rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                if_neg (by omega), if_neg (by omega)]
            have hgv1 : gVal v = M + K + (nm - 1 - j) := by
              dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_pos h2c, if_pos hp1]
            have hgv2 : gVal (next v) = 2 * nq + j := by
              dsimp only [gVal]; rw [ho2]; dsimp only
              rw [if_pos (show (next v).1.1 < nf + nm from h2c), if_neg (by omega)]; rfl
            refine ⟨j, hj, by omega, hp1, ?_⟩; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; left
              have hnp : (next v).2.1 = 3 := by rw [hnv, if_pos (by omega)]; omega
              have ho1 : oldVert_of v = none := by
                dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg (by omega)]
              have ho2 : oldVert_of (next v) = some ⟨⟨nf + (nq + j), hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                dsimp only [oldVert_of]
                rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                  if_neg (by omega), if_pos (by omega)]
                congr 1; exact vert_ext (by dsimp only; omega) (by dsimp only; omega)
              have hgv1 : gVal v = 2 * nq + j := by
                dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_pos h2c, if_neg (by omega)]
              have hgv2 : gVal (next v) = (M - 2 - (nq + j)) + K := by
                dsimp only [gVal]; rw [ho2]; dsimp only; exact congrArg (· + K) hf1
              refine ⟨j, hj, by omega, hp2, ?_⟩; omega
            · left
              have hp3 : 3 ≤ v.2.1 := by omega
              let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
                ⟨⟨nf + (nq + j), hc⟩, ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; omega⟩⟩
              have ho1 : oldVert_of v = some u := by
                dsimp only [oldVert_of, u]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_pos hp3]
              have ho2 : oldVert_of (next v) = some (next u) := by
                by_cases hlast : v.2.1 + 1 < ks'[v.1]
                · have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos hlast]
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                    if_neg (by omega), if_pos (by omega)]
                  congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                  dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                  rw [if_pos (by omega), if_pos (by omega)]; omega
                · have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg hlast]
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                    if_pos hnp]
                  congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                  dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                  rw [if_neg (by omega)]
              have hge : k ≤ (f u : ℕ) := by
                by_contra hlt; push Not at hlt
                rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
                have := congrArg (fun x : Vert _ => x.2.1) heq
                dsimp only [u] at this; omega
              have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
              have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
              refine ⟨u, ho1, ho2, hge, ?_⟩; omega
      · let i := v.1.1 - (nf + nm)
        have hi : i < nq := by omega
        have hLq : 2 ≤ ks_q[i]'hi := h2_q i hi
        have hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf]; omega
        have hL_ks' : ks'[v.1] = ks_q[i]'hi + 4 := hks'_b2 v.1 h2c
        have hL_old : (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc = ks_q[i]'hi := hold_bq i hi
        rcases hact_old i (by omega) with ⟨hc', hL', hf0, hf1⟩
        by_cases hp0 : v.2.1 = 0
        · right; right; right; right; left
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by omega)]; omega
          have ho1 : oldVert_of v = none := by
            dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
          have ho2 : oldVert_of (next v) = none := by
            dsimp only [oldVert_of]
            rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
              dif_neg (by omega), if_neg (by omega)]
          have hgv1 : gVal v = i := by dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_pos hp0]
          have hgv2 : gVal (next v) = M + 2 * K - 2 - i := by
            dsimp only [gVal]; rw [ho2]; dsimp only
            rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_pos hnp]; rfl
          refine ⟨i, hi, by omega, hp0, ?_⟩; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; right; right; right; left
            have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by omega)]; omega
            have ho1 : oldVert_of v = none := by
              dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
            have ho2 : oldVert_of (next v) = none := by
              dsimp only [oldVert_of]
              rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                dif_neg (by omega), if_neg (by omega)]
            have hgv1 : gVal v = M + 2 * K - 2 - i := by
              dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_neg (by omega), if_pos hp1]
            have hgv2 : gVal (next v) = nq + i := by
              dsimp only [gVal]; rw [ho2]; dsimp only
              rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_pos hnp]; rfl
            refine ⟨i, hi, by omega, hp1, ?_⟩; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; right; right; right; left
              have hnp : (next v).2.1 = 3 := by rw [hnv, if_pos (by omega)]; omega
              have ho1 : oldVert_of v = none := by
                dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
              have ho2 : oldVert_of (next v) = some ⟨⟨nf + i, hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                dsimp only [oldVert_of]
                rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                  dif_pos (by omega)]
                congr 1; exact vert_ext (by dsimp only; omega) (by dsimp only; omega)
              have hgv1 : gVal v = nq + i := by
                dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_pos hp2]
              have hgv2 : gVal (next v) = (M - 2 - i) + K := by
                dsimp only [gVal]; rw [ho2]; dsimp only; exact congrArg (· + K) hf1
              refine ⟨i, hi, by omega, hp2, ?_⟩; omega
            · by_cases hpL2 : v.2.1 + 2 = ks'[v.1]
              · have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
                have ho1 : oldVert_of v = some ⟨⟨nf + i, hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                  dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_pos hpL2]
                have ho2 : oldVert_of (next v) = none := by
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                    dif_neg (by omega), if_neg (by omega)]
                have hgv1 : gVal v = i + K := by dsimp only [gVal]; rw [ho1]; dsimp only; exact congrArg (· + K) hf0
                by_cases hi0 : i = 0
                · right; right; right; right; right; right; right; right; left
                  have hgv2 : gVal (next v) = M + 2 * K - 1 := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_pos (show (next v).1.1 - (nf + nm) = 0 from hi0)]
                  refine ⟨by omega, by omega, hpL2, ?_⟩; omega
                · right; right; right; right; right; right; right; left
                  have hgv2 : gVal (next v) = M + K + nm + (nq - 1 - i) := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (show ¬ (next v).1.1 - (nf + nm) = 0 from hi0)]; rfl
                  refine ⟨i, hi, by omega, by omega, hpL2, ?_⟩; omega
              · by_cases hpL3 : v.2.1 + 1 = ks'[v.1]
                · have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg (by omega)]
                  have ho1 : oldVert_of v = none := by
                    dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
                  have ho2 : oldVert_of (next v) = none := by
                    dsimp only [oldVert_of]
                    rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                      dif_neg (by omega), if_neg (by omega)]
                  have hgv2 : gVal (next v) = i := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_pos hnp]; rfl
                  by_cases hi0 : i = 0
                  · right; right; right; right; right; right; right; right; right; right
                    have hgv1 : gVal v = M + 2 * K - 1 := by
                      dsimp only [gVal]; rw [ho1]; dsimp only
                      rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi0]
                    refine ⟨by omega, by omega, hpL3, ?_⟩; omega
                  · right; right; right; right; right; right; right; right; right; left
                    have hgv1 : gVal v = M + K + nm + (nq - 1 - i) := by
                      dsimp only [gVal]; rw [ho1]; dsimp only
                      rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi0]
                    refine ⟨i, hi, by omega, by omega, hpL3, ?_⟩; omega
                · left
                  have hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] := by omega
                  let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
                    ⟨⟨nf + i, hc⟩, ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; omega⟩⟩
                  have ho1 : oldVert_of v = some u := by
                    dsimp only [oldVert_of, u]; rw [dif_neg h1, dif_neg h2c, dif_pos hp3]
                  have ho2 : oldVert_of (next v) = some (next u) := by
                    have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
                    by_cases hlast : v.2.1 + 3 = ks'[v.1]
                    · dsimp only [oldVert_of]
                      rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                        dif_neg (by omega), if_pos (by omega)]
                      congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                      dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                      rw [if_neg (by omega)]
                    · dsimp only [oldVert_of]
                      rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                        dif_pos (by omega)]
                      congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                      dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                      have hL_v : ks'[v.1.1]'v.1.2 = ks_q[i]'hi + 4 := hL_ks'
                      have hlt1 : v.2.1 + 1 < ks'[v.1.1]'v.1.2 := by omega
                      have hlt2 : v.2.1 - 2 + 1 < ks_q[i]'hi := by omega
                      rw [if_pos hlt1, if_pos hlt2]; omega
                  have hge : k ≤ (f u : ℕ) := by
                    by_contra hlt; push Not at hlt
                    rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
                    have := congrArg (fun x : Vert _ => x.2.1) heq
                    dsimp only [u] at this; omega
                  have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
                  have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
                  refine ⟨u, ho1, ho2, hge, ?_⟩; omega
  refine ⟨h2q, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := by
      simp only [f', Equiv.ofBijective_apply, gFin] at hdiff; exact hdiff
    have h1 := harc v₁; have h2 := harc v₂
    rcases h1 with ⟨u₁, ho₁, _, hge₁, hd₁⟩ | h1r
    · rcases h2 with ⟨u₂, ho₂, _, hge₂, hd₂⟩ | h2r
      · have hu : u₁ = u₂ := hf_inj (by linarith)
        subst hu; exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      · exfalso
        have ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ ((gVal (next v₁) : ℤ) - gVal v₁) = (b : ℤ) - a) :=
          ⟨(f u₁ : ℕ), (f (next u₁) : ℕ), (f u₁).2, (f (next u₁)).2, hge₁, hd₁⟩
        rcases ha with ⟨a, b, haM, hbM, hge, hd⟩
        rcases h2r with ⟨j, hj, _, _, hd2⟩ | ⟨j, hj, _, _, hd2⟩ | ⟨j, hj, _, _, hd2⟩ |
          ⟨i, hi, _, _, hd2⟩ | ⟨i, hi, _, _, hd2⟩ | ⟨i, hi, _, _, hd2⟩ |
          ⟨i, hi, hpos, _, _, hd2⟩ | ⟨hnq, _, _, hd2⟩ | ⟨i, hi, hpos, _, _, hd2⟩ |
          ⟨hnq, _, _, hd2⟩ <;> omega
    · rcases h2 with ⟨u₂, ho₂, _, hge₂, hd₂⟩ | h2r
      · exfalso
        have ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ ((gVal (next v₂) : ℤ) - gVal v₂) = (b : ℤ) - a) :=
          ⟨(f u₂ : ℕ), (f (next u₂) : ℕ), (f u₂).2, (f (next u₂)).2, hge₂, hd₂⟩
        rcases ha with ⟨a, b, haM, hbM, hge, hd⟩
        rcases h1r with ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ |
          ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ |
          ⟨i, hi, hpos, _, _, hd1⟩ | ⟨hnq, _, _, hd1⟩ | ⟨i, hi, hpos, _, _, hd1⟩ |
          ⟨hnq, _, _, hd1⟩ <;> omega
      · have hres := theorem_u_arc_inj M K k nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          ((gVal (next v₁) : ℤ) - gVal v₁) rfl rfl h2k_le_M
          (Or.inr h1r) (Or.inr (by rw [hdiff']; exact h2r))
        rcases hres with ⟨a, b, haM, hbM, hge, hd⟩ | ⟨hceq, hpeq⟩
        · exfalso
          rcases h1r with ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ |
            ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ |
            ⟨i, hi, hpos, _, _, hd1⟩ | ⟨hnq, _, _, hd1⟩ | ⟨i, hi, hpos, _, _, hd1⟩ |
            ⟨hnq, _, _, hd1⟩ <;> omega
        · have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by rcases hpeq with h | ⟨h1p, h2p⟩ | ⟨h1p, h2p⟩ <;> omega)
  · intro i
    have hi : i.1 < nq := by simpa [nq] using i.2
    let cidx : Fin ks'.length := ⟨(ks_free ++ ks_m.map (· + 2)).length + i.1, by have := i.2; simp [ks'] at this ⊢; omega⟩
    have hc1 : ¬ (cidx.1 < nf) := by simp [cidx, nf]; omega
    have hc2 : ¬ (cidx.1 < nf + nm) := by simp [cidx, nf, nm]
    have hL : ks'[cidx] = ks_q[i.1]'hi + 4 := by
      have := hks'_b2 cidx hc2
      have hsub : cidx.1 - (nf + nm) = i.1 := by simp [cidx, nf, nm]
      simpa [hsub] using this
    have hsub : cidx.1 - (nf + nm) = i.1 := by simp [cidx, nf, nm]
    constructor
    · change gVal ⟨cidx, ⟨0, _⟩⟩ = i.1
      have ho : oldVert_of ⟨cidx, ⟨0, by omega⟩⟩ = none := by
        dsimp only [oldVert_of]; rw [dif_neg hc1, dif_neg hc2, dif_neg (by omega), if_neg (by omega)]
      dsimp only [gVal]; rw [ho]; dsimp only; rw [if_neg hc2, if_pos rfl]; exact hsub
    · change gVal ⟨cidx, ⟨1, _⟩⟩ = ks'.sum - 2 - i.1
      have ho : oldVert_of ⟨cidx, ⟨1, by omega⟩⟩ = none := by
        dsimp only [oldVert_of]; rw [dif_neg hc1, dif_neg hc2, dif_neg (by omega), if_neg (by omega)]
      dsimp only [gVal]; rw [ho]; dsimp only; rw [if_neg hc2, if_neg (by decide), if_pos rfl, hsub, hM']

/-- **Theorem U (Full Arbitrary Lengthening):** -/
private lemma theorem_u_lengthen : ∀ (N : ℕ) (ks_free ks_act es : List ℕ),
    es.sum ≤ N →
    es.length = ks_act.length →
    es.Pairwise (· ≥ ·) →
    HasStateU ks_free ks_act →
    HasCycleGDL (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
  intro N
  induction N with
  | zero =>
    intro ks_free ks_act es hsum hlen _ hU
    have hall0 : ∀ e ∈ es, e = 0 := fun e he => by
      have := List.le_sum_of_mem he; omega
    have hzip : List.zipWith (fun a e => a + 2 * e) ks_act es = ks_act := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_zipWith]
      have he0 : es[i]'(by omega) = 0 := hall0 _ (List.getElem_mem _)
      omega
    rw [hzip]
    exact hasStateU_toGDL hU
  | succ N ih =>
    intro ks_free ks_act es hsum hlen hsorted hU
    let es_pos := es.takeWhile (· > 0)
    let es_zero := es.dropWhile (· > 0)
    have he_split : es = es_pos ++ es_zero := (List.takeWhile_append_dropWhile).symm
    have hzero_all : ∀ e ∈ es_zero, e = 0 := by
      intro e he
      cases hdw : es_zero with
      | nil => simp [hdw] at he
      | cons z tl =>
        have hz0 : z = 0 := by
          have hnz := dropWhile_head_false (fun x => decide (x > 0)) es z tl hdw
          simp at hnz; exact hnz
        have hpw_dw : (z :: tl).Pairwise (· ≥ ·) := by
          rw [← hdw]; have := hsorted; rw [he_split] at this
          exact (List.pairwise_append.mp this).2.1
        rw [hdw] at he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hz0
        · have := (List.pairwise_cons.mp hpw_dw).1 e hmem; omega
    have hpos_all : ∀ e ∈ es_pos, 1 ≤ e := fun e he => by
      have := List.mem_takeWhile_imp he; simp at this; omega
    let p := es_pos.length
    let ks_pos := ks_act.take p
    let ks_zero := ks_act.drop p
    have hks_split : ks_act = ks_pos ++ ks_zero := (List.take_append_drop p ks_act).symm
    have hp_le : p ≤ ks_act.length := by
      have : p ≤ es.length := length_takeWhile_le_self _ _; omega
    have hU_pos : HasStateU (ks_free ++ ks_zero) ks_pos := by
      rw [hks_split] at hU; exact hasStateU_freeze_right hU
    cases hpos_eq : es_pos with
    | nil =>
      have hzip : List.zipWith (fun a e => a + 2 * e) ks_act es = ks_act := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp only [List.getElem_zipWith]
        have he0 : es[i]'(by omega) = 0 := by
          have : es = es_zero := by rw [he_split, hpos_eq]; rfl
          exact hzero_all _ (by rw [← this]; exact List.getElem_mem _)
        omega
      rw [hzip]; exact hasStateU_toGDL hU
    | cons _ _ =>
      let es_q := es_pos.takeWhile (· ≥ 2)
      let es_m := es_pos.dropWhile (· ≥ 2)
      have hpos_split : es_pos = es_q ++ es_m := (List.takeWhile_append_dropWhile).symm
      have hpw_pos : es_pos.Pairwise (· ≥ ·) := by
        have := hsorted; rw [he_split] at this
        exact (List.pairwise_append.mp this).1
      have hq_all : ∀ e ∈ es_q, 2 ≤ e := fun e he => by
        have := List.mem_takeWhile_imp he; simp at this; omega
      have hm_all : ∀ e ∈ es_m, e = 1 := by
        intro e he
        have hge1 : 1 ≤ e := hpos_all e (by rw [hpos_split]; exact List.mem_append_right _ he)
        cases hdw : es_m with
        | nil => simp [hdw] at he
        | cons z tl =>
          have hz_le1 : z ≤ 1 := by
            have hnz := dropWhile_head_false (fun x => decide (x ≥ 2)) es_pos z tl hdw
            simp at hnz; omega
          have hpw_m : (z :: tl).Pairwise (· ≥ ·) := by
            rw [← hdw]; rw [hpos_split] at hpw_pos
            exact (List.pairwise_append.mp hpw_pos).2.1
          rw [hdw] at he
          rcases List.mem_cons.mp he with rfl | hmem
          · omega
          · have := (List.pairwise_cons.mp hpw_m).1 e hmem; omega
      let q := es_q.length
      let ks_q := ks_pos.take q
      let ks_m := ks_pos.drop q
      have hks_pos_split : ks_pos = ks_q ++ ks_m := (List.take_append_drop q ks_pos).symm
      have hlen_pos : ks_pos.length = es_pos.length := by simp [ks_pos, p, hp_le]
      have hlen_q : ks_q.length = es_q.length := by
        have : q ≤ es_pos.length := length_takeWhile_le_self _ _
        simp [ks_q, q]; omega
      have hlen_m : ks_m.length = es_m.length := by
        have : es_pos.length = es_q.length + es_m.length := by
          rw [hpos_split, List.length_append]
        simp [ks_m, q]; omega
      have hU_next : HasStateU ((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) := by
        rw [hks_pos_split] at hU_pos; exact theorem_u_layer hU_pos
      let es_q' := es_q.map (· - 2)
      have hlen_q' : es_q'.length = (ks_q.map (· + 4)).length := by simp [es_q', hlen_q]
      have hpw_q' : es_q'.Pairwise (· ≥ ·) := by
        have hpw_q : es_q.Pairwise (· ≥ ·) := by
          rw [hpos_split] at hpw_pos; exact (List.pairwise_append.mp hpw_pos).1
        exact List.Pairwise.map _ (fun {a b} hab => by omega) hpw_q
      have hsum_q' : es_q'.sum ≤ N := by
        have hsum_pos : es_pos.sum ≤ es.sum := by
          rw [he_split, List.sum_append]; omega
        have hq_drop : es_q'.sum + 2 * es_q.length = es_q.sum := by
          have : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ e) → (l.map (· - 2)).sum + 2 * l.length = l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              have ha := hl a List.mem_cons_self
              have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp at this ⊢; omega
          exact this es_q hq_all
        have hpos_sum_eq : es_pos.sum = es_q.sum + es_m.sum := by
          rw [hpos_split, List.sum_append]
        have hm_sum_eq : es_m.sum = es_m.length := by
          have : ∀ l : List ℕ, (∀ e ∈ l, e = 1) → l.sum = l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              have ha := hl a List.mem_cons_self
              have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp [ha, this]; omega
          exact this es_m hm_all
        have hne_both : 1 ≤ es_q.length + es_m.length := by
          have : es_pos.length = es_q.length + es_m.length := by
            rw [hpos_split, List.length_append]
          rw [hpos_eq] at this; simp at this; omega
        omega
      have hGDL_next := ih ((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) es_q'
        hsum_q' hlen_q' hpw_q' hU_next
      have hzip_q : List.zipWith (fun a e => a + 2 * e) (ks_q.map (· + 4)) es_q' =
          List.zipWith (fun a e => a + 2 * e) ks_q es_q := by
        apply List.ext_getElem (by simp [hlen_q, es_q'])
        intro i hi1 hi2
        have hiq : i < es_q.length := by simp [es_q', hlen_q] at hi1; exact hi1
        simp only [List.getElem_zipWith, List.getElem_map, es_q']
        have := hq_all _ (List.getElem_mem hiq)
        omega
      have hzip_m : List.zipWith (fun a e => a + 2 * e) ks_m es_m = ks_m.map (· + 2) := by
        apply List.ext_getElem (by simp [hlen_m])
        intro i hi1 hi2
        have him : i < es_m.length := by simp [hlen_m] at hi1; exact hi1
        simp only [List.getElem_zipWith, List.getElem_map]
        have := hm_all _ (List.getElem_mem him)
        omega
      have hzip_z : List.zipWith (fun a e => a + 2 * e) ks_zero es_zero = ks_zero := by
        have hlen_z : ks_zero.length = es_zero.length := by
          have : es.length = es_pos.length + es_zero.length := by rw [he_split, List.length_append]
          simp [ks_zero, p]; omega
        apply List.ext_getElem (by simp [hlen_z])
        intro i hi1 hi2
        have hiz : i < es_zero.length := by simp [hlen_z] at hi1; exact hi1
        simp only [List.getElem_zipWith]
        have := hzero_all _ (List.getElem_mem hiz)
        omega
      have hzip_all : List.zipWith (fun a e => a + 2 * e) ks_act es =
          List.zipWith (fun a e => a + 2 * e) ks_q es_q ++ ks_m.map (· + 2) ++ ks_zero := by
        conv_lhs => rw [hks_split, he_split]
        rw [List.zipWith_append hlen_pos, hks_pos_split, hpos_split,
          List.zipWith_append hlen_q, hzip_m, hzip_z]
      have hperm : List.Perm
          (((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) ++
            List.zipWith (fun a e => a + 2 * e) (ks_q.map (· + 4)) es_q')
          (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
        rw [hzip_q, hzip_all]
        simp only [List.append_assoc]
        apply List.Perm.append_left
        have h1 : List.Perm (ks_zero ++ (ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q))
            ((ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q) ++ ks_zero) :=
          List.perm_append_comm
        have h2 : List.Perm (ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q)
            (List.zipWith (fun a e => a + 2 * e) ks_q es_q ++ ks_m.map (· + 2)) :=
          List.perm_append_comm
        simpa only [List.append_assoc] using h1.trans (h2.append_right ks_zero)
      exact hasCycleGDL_of_perm hperm hGDL_next

-- ============================================================================
-- 2.2. HP Lemma 3 (`add_even_cycle`) & HP Lemma 2 (`add_two_c4`)
-- ============================================================================

/-- **HP Lemma 3:** For `k = 1` or `k ≥ 3`, adding `C_{2k}` to ANY GDL preserves `HasCycleGDL`. -/
private lemma add_even_cycle {ks : List ℕ} (k : ℕ) (hk : k = 1 ∨ 3 ≤ k)
    (hG : HasCycleGDL ks) : HasCycleGDL ((2 * k) :: ks) := by
  rcases hG with ⟨f, hf_inj⟩
  let m := ks.sum
  let ks' := (2 * k) :: ks
  have hsum' : ks'.sum = m + 2 * k := by simp [ks', m]; omega
  let b : ℕ → ℕ := fun j =>
    if k % 2 = 1 then j
    else if j = 0 then 0
    else if j ≤ k / 2 then 2 * j - 1
    else 2 * k - 2 * j
  have hb_lt : ∀ j < k, b j < k := by
    intro j hj; dsimp only [b]; split_ifs <;> omega
  have hb_inj : ∀ j₁ < k, ∀ j₂ < k, b j₁ = b j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only [b] at heq
    by_cases hpar : k % 2 = 1
    · simp only [hpar, ↓reduceIte] at heq; exact heq
    · simp only [hpar, ↓reduceIte] at heq; split_ifs at heq <;> omega
  have hbsum_cases : ∀ j < k, k % 2 = 0 → 4 ≤ k →
      (j = 0 ∧ b j + b ((j + 1) % k) = 1) ∨
      (1 ≤ j ∧ j < k / 2 ∧ b j + b ((j + 1) % k) = 4 * j) ∨
      (j = k / 2 ∧ b j + b ((j + 1) % k) = 2 * k - 3) ∨
      (k / 2 < j ∧ j + 1 < k ∧ b j + b ((j + 1) % k) = 4 * k - 4 * j - 2) ∨
      (j + 1 = k ∧ b j + b ((j + 1) % k) = 2) := by
    intro j hj hpar hk4
    have hmod : (j + 1) % k = if j + 1 < k then j + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : j + 1 = k := by omega
        rw [this, Nat.mod_self]
    rw [hmod]
    by_cases h0 : j = 0
    · left; refine ⟨h0, ?_⟩; dsimp only [b]; simp [hpar, h0, show 1 < k by omega, show 1 ≤ k / 2 by omega]
    · by_cases hlt1 : j < k / 2
      · right; left; refine ⟨by omega, hlt1, ?_⟩
        dsimp only [b]
        simp only [hpar, (by decide : ¬ (0 = 1)), h0, show j + 1 < k by omega,
          show j ≤ k / 2 by omega, show j + 1 ≤ k / 2 by omega, show j + 1 ≠ 0 by omega, ↓reduceIte]
        omega
      · by_cases heq : j = k / 2
        · right; right; left; refine ⟨heq, ?_⟩
          dsimp only [b]
          simp only [hpar, (by decide : ¬ (0 = 1)), h0, show j + 1 < k by omega,
            show j ≤ k / 2 by omega, show ¬ (j + 1 ≤ k / 2) by omega, show j + 1 ≠ 0 by omega, ↓reduceIte]
          omega
        · by_cases hlast : j + 1 < k
          · right; right; right; left; refine ⟨by omega, hlast, ?_⟩
            dsimp only [b]
            simp only [hpar, (by decide : ¬ (0 = 1)), h0, hlast,
              show ¬ (j ≤ k / 2) by omega, show ¬ (j + 1 ≤ k / 2) by omega, show j + 1 ≠ 0 by omega, ↓reduceIte]
            omega
          · right; right; right; right; refine ⟨by omega, ?_⟩
            dsimp only [b]
            simp only [hpar, (by decide : ¬ (0 = 1)), h0, hlast,
              show ¬ (j ≤ k / 2) by omega, ↓reduceIte]
            omega
  have hbsum_inj : ∀ j₁ < k, ∀ j₂ < k,
      b j₁ + b ((j₁ + 1) % k) = b j₂ + b ((j₂ + 1) % k) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_cases hk1 : k = 1
    · omega
    · have hk3 : 3 ≤ k := by omega
      by_cases hpar : k % 2 = 1
      · have hmod : ∀ j < k, (j + 1) % k = if j + 1 < k then j + 1 else 0 := fun j hj => by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : j + 1 = k := by omega
            rw [this, Nat.mod_self]
        rw [hmod j₁ hj₁, hmod j₂ hj₂] at heq
        simp only [b, hpar, ↓reduceIte] at heq
        split_ifs at heq <;> omega
      · have hpar0 : k % 2 = 0 := by omega
        have hk4 : 4 ≤ k := by omega
        rcases hbsum_cases j₁ hj₁ hpar0 hk4 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
        rcases hbsum_cases j₂ hj₂ hpar0 hk4 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
        omega
  have hL0 : ∀ v : Vert ks', v.1.1 = 0 → ks'[v.1] = 2 * k := fun v h =>
    getElem_cons_zero_of_eq (2 * k) ks v.1.1 v.1.2 h
  have hLsucc : ∀ (v : Vert ks') (h : v.1.1 ≠ 0),
      ks'[v.1] = ks[v.1.1 - 1]'(by have := v.1.2; simp [ks'] at this; omega) := fun v h =>
    getElem_cons_succ_of_ne (2 * k) ks v.1.1 v.1.2 h
  let oldOf : ∀ (v : Vert ks'), v.1.1 ≠ 0 → Vert ks := fun v h0 =>
    ⟨⟨v.1.1 - 1, by have := v.1.2; simp [ks'] at this; omega⟩,
     ⟨v.2.1, by have := v.2.2; have := hLsucc v h0; simp only [Fin.getElem_fin]; omega⟩⟩
  let gVal : Vert ks' → ℕ := fun v =>
    if h0 : v.1.1 = 0 then
      if v.2.1 % 2 = 0 then b (v.2.1 / 2)
      else m + 2 * k - 1 - b (v.2.1 / 2)
    else (f (oldOf v h0) : ℕ) + k
  have hgVal_lt : ∀ v : Vert ks', gVal v < m + 2 * k := by
    intro v; dsimp only [gVal]
    split_ifs with h0 hp
    · have hj : v.2.1 / 2 < k := by have := v.2.2; have := hL0 v h0; omega
      have := hb_lt _ hj; omega
    · have hj : v.2.1 / 2 < k := by have := v.2.2; have := hL0 v h0; omega
      have := hb_lt _ hj; omega
    · have := (f (oldOf v h0)).2; omega
  have hgVal_inj : Function.Injective gVal := by
    intro v₁ v₂ heq
    dsimp only [gVal] at heq
    by_cases h1 : v₁.1.1 = 0 <;> by_cases h2 : v₂.1.1 = 0
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj1 : v₁.2.1 / 2 < k := by have := v₁.2.2; have := hL0 v₁ h1; omega
      have hj2 : v₂.2.1 / 2 < k := by have := v₂.2.2; have := hL0 v₂ h2; omega
      have hb1 := hb_lt _ hj1; have hb2 := hb_lt _ hj2
      by_cases p1 : v₁.2.1 % 2 = 0 <;> by_cases p2 : v₂.2.1 % 2 = 0
      · simp only [p1, p2, ↓reduceIte] at heq
        have hjeq := hb_inj _ hj1 _ hj2 heq
        exact vert_ext (by omega) (by omega)
      · simp only [p1, p2, ↓reduceIte] at heq; omega
      · simp only [p1, p2, ↓reduceIte] at heq; omega
      · simp only [p1, p2, ↓reduceIte] at heq
        have hjeq := hb_inj _ hj1 _ hj2 (by omega)
        exact vert_ext (by omega) (by omega)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj1 : v₁.2.1 / 2 < k := by have := v₁.2.2; have := hL0 v₁ h1; omega
      have hb1 := hb_lt _ hj1; have hf2 := (f (oldOf v₂ h2)).2
      split_ifs at heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj2 : v₂.2.1 / 2 < k := by have := v₂.2.2; have := hL0 v₂ h2; omega
      have hb2 := hb_lt _ hj2; have hf1 := (f (oldOf v₁ h1)).2
      split_ifs at heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hu : oldOf v₁ h1 = oldOf v₂ h2 := f.injective (by ext; omega)
      have h1f := congrArg (fun x : Vert ks => x.1.1) hu
      have h2f := congrArg (fun x : Vert ks => x.2.1) hu
      dsimp only [oldOf] at h1f h2f
      exact vert_ext (by omega) h2f
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hsum']; exact hgVal_lt v⟩
  have hgFin_inj : Function.Injective gFin := fun v₁ v₂ h => hgVal_inj (congrArg Fin.val h)
  have hcard : Fintype.card (Vert ks') = Fintype.card (Fin ks'.sum) := by
    rw [card_vert_eq_sum, Fintype.card_fin]
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr ⟨hgFin_inj, hcard⟩)
  refine ⟨f', ?_⟩
  intro v₁ v₂ hdiff
  have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := by
    simp only [f', Equiv.ofBijective_apply, gFin] at hdiff; exact hdiff
  have hcase : ∀ v : Vert ks',
      (v.1.1 = 0 ∧ v.2.1 % 2 = 0 ∧ v.2.1 / 2 < k ∧
        (gVal (next v) : ℤ) - gVal v = (m : ℤ) + 2 * k - 1 - 2 * b (v.2.1 / 2)) ∨
      (v.1.1 = 0 ∧ v.2.1 % 2 = 1 ∧ v.2.1 / 2 < k ∧
        (gVal (next v) : ℤ) - gVal v = -((m : ℤ) + 2 * k - 1 - b (v.2.1 / 2) - b ((v.2.1 / 2 + 1) % k))) ∨
      (∃ u : Vert ks, v.1.1 = u.1.1 + 1 ∧ v.2.1 = u.2.1 ∧
        (gVal (next v) : ℤ) - gVal v = ((f (next u) : ℕ) : ℤ) - (f u : ℕ)) := by
    intro v
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    have hnv1 : (next v).1 = v.1 := rfl
    by_cases h0 : v.1.1 = 0
    · have hL := hL0 v h0
      have hv2 := v.2.2
      have hj : v.2.1 / 2 < k := by omega
      have hbj := hb_lt _ hj
      by_cases hp : v.2.1 % 2 = 0
      · left
        have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
        have hnp_mod : (next v).2.1 % 2 ≠ 0 := by omega
        have hnp_div : (next v).2.1 / 2 = v.2.1 / 2 := by omega
        refine ⟨h0, hp, hj, ?_⟩
        simp only [gVal, hnv1, h0, ↓reduceDIte, hp, hnp_mod, hnp_div, ↓reduceIte]
        omega
      · right; left
        have hp1 : v.2.1 % 2 = 1 := by omega
        have hnp_mod : (next v).2.1 % 2 = 0 := by rw [hnv]; split_ifs <;> omega
        have hnp_div : (next v).2.1 / 2 = (v.2.1 / 2 + 1) % k := by
          rw [hnv]
          by_cases hlt : v.2.1 + 1 < ks'[v.1]
          · rw [if_pos hlt]
            have hlt2 : v.2.1 / 2 + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt2]; omega
          · rw [if_neg hlt]
            have heq2 : v.2.1 / 2 + 1 = k := by omega
            rw [heq2, Nat.mod_self]
        have hbj2 := hb_lt ((v.2.1 / 2 + 1) % k) (Nat.mod_lt _ (by omega : 0 < k))
        refine ⟨h0, hp1, hj, ?_⟩
        simp only [gVal, hnv1, h0, ↓reduceDIte, hp, hnp_mod, hnp_div, ↓reduceIte]
        omega
    · right; right
      have hL := hLsucc v h0
      let u : Vert ks := oldOf v h0
      refine ⟨u, by dsimp [u, oldOf]; omega, rfl, ?_⟩
      have hnext_eq : oldOf (next v) h0 = next u := by
        refine vert_ext (a := oldOf (next v) h0) (b := next u) rfl ?_
        dsimp only [oldOf, u, next]
        simp only [finRotate_val_eq, Fin.getElem_fin]
        by_cases hlt : v.2.1 + 1 < ks'[v.1]
        · rw [if_pos (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_pos (by rw [← hL]; exact hlt)]
        · rw [if_neg (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_neg (by rw [← hL]; exact hlt)]
      have hgv1 : gVal v = (f u : ℕ) + k := by dsimp only [gVal]; rw [dif_neg h0]
      have hgv2 : gVal (next v) = (f (next u) : ℕ) + k := by
        dsimp only [gVal]; rw [dif_neg (show (next v).1.1 ≠ 0 from h0), hnext_eq]
      omega
  rcases hcase v₁ with ⟨h0₁, hp₁, hj₁, hd₁⟩ | ⟨h0₁, hp₁, hj₁, hd₁⟩ | ⟨u₁, hc₁, hp₁, hd₁⟩ <;>
  rcases hcase v₂ with ⟨h0₂, hp₂, hj₂, hd₂⟩ | ⟨h0₂, hp₂, hj₂, hd₂⟩ | ⟨u₂, hc₂, hp₂, hd₂⟩
  · have hjeq := hb_inj _ hj₁ _ hj₂ (by omega)
    exact vert_ext (by omega) (by omega)
  · have := hb_lt _ hj₁; have := hb_lt _ hj₂; have := hb_lt ((v₂.2.1 / 2 + 1) % k) (Nat.mod_lt _ (by omega : 0 < k)); omega
  · have := hb_lt _ hj₁; have := (f u₂).2; have := (f (next u₂)).2; omega
  · have := hb_lt _ hj₁; have := hb_lt _ hj₂; have := hb_lt ((v₁.2.1 / 2 + 1) % k) (Nat.mod_lt _ (by omega : 0 < k)); omega
  · have hjeq := hbsum_inj _ hj₁ _ hj₂ (by omega)
    exact vert_ext (by omega) (by omega)
  · have := hb_lt _ hj₁; have := hb_lt ((v₁.2.1 / 2 + 1) % k) (Nat.mod_lt _ (by omega : 0 < k))
    have := (f u₂).2; have := (f (next u₂)).2; omega
  · have := hb_lt _ hj₂; have := (f u₁).2; have := (f (next u₁)).2; omega
  · have := hb_lt _ hj₂; have := hb_lt ((v₂.2.1 / 2 + 1) % k) (Nat.mod_lt _ (by omega : 0 < k))
    have := (f u₁).2; have := (f (next u₁)).2; omega
  · have hu : u₁ = u₂ := hf_inj (by linarith)
    subst hu; exact vert_ext (by omega) (by omega)

/-- **HP Lemma 2:** Adding `2 C_4` to ANY GDL preserves `HasCycleGDL`. -/
private lemma add_two_c4 {ks : List ℕ} (hG : HasCycleGDL ks) : HasCycleGDL (4 :: 4 :: ks) := by
  rcases hG with ⟨f, hf_inj⟩
  let m := ks.sum
  let ks' := 4 :: 4 :: ks
  have hsum' : ks'.sum = m + 8 := by simp [ks', m]; omega
  have hL0 : ∀ v : Vert ks', v.1.1 = 0 → ks'[v.1] = 4 := fun v h =>
    getElem_cons_zero_of_eq 4 (4 :: ks) v.1.1 v.1.2 h
  have hL1 : ∀ v : Vert ks', v.1.1 = 1 → ks'[v.1] = 4 := fun v h =>
    getElem_cons2_of_eq1 4 4 ks v.1.1 v.1.2 h
  have hL2 : ∀ (v : Vert ks') (h0 : v.1.1 ≠ 0) (h1 : v.1.1 ≠ 1),
      ks'[v.1] = ks[v.1.1 - 2]'(by have := v.1.2; simp [ks'] at this; omega) := fun v h0 h1 =>
    getElem_cons2_of_ge2 4 4 ks v.1.1 v.1.2 h0 h1
  let c0Val : ℕ → ℕ := fun p => if p = 0 then 0 else if p = 1 then m + 5 else if p = 2 then 3 else m + 6
  let c1Val : ℕ → ℕ := fun p => if p = 0 then 1 else if p = 1 then m + 7 else if p = 2 then 2 else m + 4
  let oldOf : ∀ (v : Vert ks'), v.1.1 ≠ 0 → v.1.1 ≠ 1 → Vert ks := fun v h0 h1 =>
    ⟨⟨v.1.1 - 2, by have := v.1.2; simp [ks'] at this; omega⟩,
     ⟨v.2.1, by have := v.2.2; have := hL2 v h0 h1; simp only [Fin.getElem_fin]; omega⟩⟩
  let gVal : Vert ks' → ℕ := fun v =>
    if h0 : v.1.1 = 0 then c0Val v.2.1
    else if h1 : v.1.1 = 1 then c1Val v.2.1
    else (f (oldOf v h0 h1) : ℕ) + 4
  have hgVal_lt : ∀ v : Vert ks', gVal v < m + 8 := by
    intro v; dsimp only [gVal]
    by_cases h0 : v.1.1 = 0
    · rw [dif_pos h0]; dsimp only [c0Val]; split_ifs <;> omega
    · by_cases h1 : v.1.1 = 1
      · rw [dif_neg h0, dif_pos h1]; dsimp only [c1Val]; split_ifs <;> omega
      · rw [dif_neg h0, dif_neg h1]
        have hu : (f (oldOf v h0 h1) : ℕ) < m := (f (oldOf v h0 h1)).2; omega
  have hgVal_inj : Function.Injective gVal := by
    intro v₁ v₂ heq
    dsimp only [gVal] at heq
    by_cases h10 : v₁.1.1 = 0 <;> by_cases h20 : v₂.1.1 = 0
    · simp only [h10, h20, ↓reduceDIte, c0Val] at heq
      have hp1 : v₁.2.1 < 4 := by have := v₁.2.2; have := hL0 v₁ h10; omega
      have hp2 : v₂.2.1 < 4 := by have := v₂.2.2; have := hL0 v₂ h20; omega
      split_ifs at heq <;> try omega
      all_goals exact vert_ext (by omega) (by omega)
    · by_cases h21 : v₂.1.1 = 1
      · rw [dif_pos h10, dif_neg h20, dif_pos h21] at heq; dsimp only [c0Val, c1Val] at heq
        split_ifs at heq <;> omega
      · rw [dif_pos h10, dif_neg h20, dif_neg h21] at heq; dsimp only [c0Val] at heq
        have hu : (f (oldOf v₂ h20 h21) : ℕ) < m := (f (oldOf v₂ h20 h21)).2
        split_ifs at heq <;> omega
    · by_cases h11 : v₁.1.1 = 1
      · rw [dif_neg h10, dif_pos h11, dif_pos h20] at heq; dsimp only [c0Val, c1Val] at heq
        split_ifs at heq <;> omega
      · rw [dif_neg h10, dif_neg h11, dif_pos h20] at heq; dsimp only [c0Val] at heq
        have hu : (f (oldOf v₁ h10 h11) : ℕ) < m := (f (oldOf v₁ h10 h11)).2
        split_ifs at heq <;> omega
    · by_cases h11 : v₁.1.1 = 1 <;> by_cases h21 : v₂.1.1 = 1
      · rw [dif_neg h10, dif_pos h11, dif_neg h20, dif_pos h21] at heq; dsimp only [c1Val] at heq
        have hp1 : v₁.2.1 < 4 := by have := v₁.2.2; have := hL1 v₁ h11; omega
        have hp2 : v₂.2.1 < 4 := by have := v₂.2.2; have := hL1 v₂ h21; omega
        split_ifs at heq <;> try omega
        all_goals exact vert_ext (by omega) (by omega)
      · rw [dif_neg h10, dif_pos h11, dif_neg h20, dif_neg h21] at heq; dsimp only [c1Val] at heq
        have hu : (f (oldOf v₂ h20 h21) : ℕ) < m := (f (oldOf v₂ h20 h21)).2
        split_ifs at heq <;> omega
      · rw [dif_neg h10, dif_neg h11, dif_neg h20, dif_pos h21] at heq; dsimp only [c1Val] at heq
        have hu : (f (oldOf v₁ h10 h11) : ℕ) < m := (f (oldOf v₁ h10 h11)).2
        split_ifs at heq <;> omega
      · rw [dif_neg h10, dif_neg h11, dif_neg h20, dif_neg h21] at heq
        have hu : oldOf v₁ h10 h11 = oldOf v₂ h20 h21 := f.injective (by ext; omega)
        have h1f := congrArg (fun x : Vert ks => x.1.1) hu
        have h2f := congrArg (fun x : Vert ks => x.2.1) hu
        dsimp only [oldOf] at h1f h2f
        exact vert_ext (by omega) h2f
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hsum']; exact hgVal_lt v⟩
  have hgFin_inj : Function.Injective gFin := fun v₁ v₂ h => hgVal_inj (congrArg Fin.val h)
  have hcard : Fintype.card (Vert ks') = Fintype.card (Fin ks'.sum) := by
    rw [card_vert_eq_sum, Fintype.card_fin]
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr ⟨hgFin_inj, hcard⟩)
  refine ⟨f', ?_⟩
  intro v₁ v₂ hdiff
  have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := by
    simp only [f', Equiv.ofBijective_apply, gFin] at hdiff; exact hdiff
  have hcase : ∀ v : Vert ks',
      (v.1.1 = 0 ∧ v.2.1 = 0 ∧ (gVal (next v) : ℤ) - gVal v = (m : ℤ) + 5) ∨
      (v.1.1 = 0 ∧ v.2.1 = 1 ∧ (gVal (next v) : ℤ) - gVal v = -((m : ℤ) + 2)) ∨
      (v.1.1 = 0 ∧ v.2.1 = 2 ∧ (gVal (next v) : ℤ) - gVal v = (m : ℤ) + 3) ∨
      (v.1.1 = 0 ∧ v.2.1 = 3 ∧ (gVal (next v) : ℤ) - gVal v = -((m : ℤ) + 6)) ∨
      (v.1.1 = 1 ∧ v.2.1 = 0 ∧ (gVal (next v) : ℤ) - gVal v = (m : ℤ) + 6) ∨
      (v.1.1 = 1 ∧ v.2.1 = 1 ∧ (gVal (next v) : ℤ) - gVal v = -((m : ℤ) + 5)) ∨
      (v.1.1 = 1 ∧ v.2.1 = 2 ∧ (gVal (next v) : ℤ) - gVal v = (m : ℤ) + 2) ∨
      (v.1.1 = 1 ∧ v.2.1 = 3 ∧ (gVal (next v) : ℤ) - gVal v = -((m : ℤ) + 3)) ∨
      (∃ u : Vert ks, v.1.1 = u.1.1 + 2 ∧ v.2.1 = u.2.1 ∧
        (gVal (next v) : ℤ) - gVal v = ((f (next u) : ℕ) : ℤ) - (f u : ℕ)) := by
    intro v
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    have hnv1 : (next v).1 = v.1 := rfl
    by_cases h0 : v.1.1 = 0
    · have hL := hL0 v h0
      have hp : v.2.1 < 4 := by have := v.2.2; omega
      have hgv : ∀ p, (∀ w : Vert ks', w.1 = v.1 → w.2.1 = p → gVal w = c0Val p) := fun p w hw1 hw2 => by
        dsimp only [gVal]; rw [dif_pos (by rw [hw1]; exact h0), hw2]
      by_cases hp0 : v.2.1 = 0
      · left; have hnp : (next v).2.1 = 1 := by simp only [hnv, hL, hp0]; decide
        refine ⟨h0, hp0, ?_⟩
        rw [hgv 1 (next v) hnv1 hnp, hgv 0 v rfl hp0]; simp [c0Val]
      · by_cases hp1 : v.2.1 = 1
        · right; left; have hnp : (next v).2.1 = 2 := by simp only [hnv, hL, hp1]; decide
          refine ⟨h0, hp1, ?_⟩
          rw [hgv 2 (next v) hnv1 hnp, hgv 1 v rfl hp1]; simp [c0Val]; omega
        · by_cases hp2 : v.2.1 = 2
          · right; right; left; have hnp : (next v).2.1 = 3 := by simp only [hnv, hL, hp2]; decide
            refine ⟨h0, hp2, ?_⟩
            rw [hgv 3 (next v) hnv1 hnp, hgv 2 v rfl hp2]; simp [c0Val]; omega
          · have hp3 : v.2.1 = 3 := by omega
            right; right; right; left; have hnp : (next v).2.1 = 0 := by simp only [hnv, hL, hp3]; decide
            refine ⟨h0, hp3, ?_⟩
            rw [hgv 0 (next v) hnv1 hnp, hgv 3 v rfl hp3]; simp [c0Val]
    · by_cases h1 : v.1.1 = 1
      · have hL := hL1 v h1
        have hp : v.2.1 < 4 := by have := v.2.2; omega
        have hgv : ∀ p, (∀ w : Vert ks', w.1 = v.1 → w.2.1 = p → gVal w = c1Val p) := fun p w hw1 hw2 => by
          dsimp only [gVal]; rw [dif_neg (by rw [hw1]; exact h0), dif_pos (by rw [hw1]; exact h1), hw2]
        by_cases hp0 : v.2.1 = 0
        · right; right; right; right; left; have hnp : (next v).2.1 = 1 := by simp only [hnv, hL, hp0]; decide
          refine ⟨h1, hp0, ?_⟩
          rw [hgv 1 (next v) hnv1 hnp, hgv 0 v rfl hp0]; simp [c1Val]; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; right; right; right; left; have hnp : (next v).2.1 = 2 := by simp only [hnv, hL, hp1]; decide
            refine ⟨h1, hp1, ?_⟩
            rw [hgv 2 (next v) hnv1 hnp, hgv 1 v rfl hp1]; simp [c1Val]; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; right; right; right; left; have hnp : (next v).2.1 = 3 := by simp only [hnv, hL, hp2]; decide
              refine ⟨h1, hp2, ?_⟩
              rw [hgv 3 (next v) hnv1 hnp, hgv 2 v rfl hp2]; simp [c1Val]; omega
            · have hp3 : v.2.1 = 3 := by omega
              right; right; right; right; right; right; right; left
              have hnp : (next v).2.1 = 0 := by simp only [hnv, hL, hp3]; decide
              refine ⟨h1, hp3, ?_⟩
              rw [hgv 0 (next v) hnv1 hnp, hgv 3 v rfl hp3]; simp [c1Val]; omega
      · right; right; right; right; right; right; right; right
        have hL := hL2 v h0 h1
        let u : Vert ks := oldOf v h0 h1
        refine ⟨u, by dsimp [u, oldOf]; omega, rfl, ?_⟩
        have hnext_eq : oldOf (next v) h0 h1 = next u := by
          refine vert_ext (a := oldOf (next v) h0 h1) (b := next u) rfl ?_
          dsimp only [oldOf, u, next]
          simp only [finRotate_val_eq, Fin.getElem_fin]
          by_cases hlt : v.2.1 + 1 < ks'[v.1]
          · rw [if_pos (by simp only [Fin.getElem_fin] at hlt; exact hlt),
                if_pos (by rw [← hL]; exact hlt)]
          · rw [if_neg (by simp only [Fin.getElem_fin] at hlt; exact hlt),
                if_neg (by rw [← hL]; exact hlt)]
        have hgv1 : gVal v = (f u : ℕ) + 4 := by dsimp only [gVal]; rw [dif_neg h0, dif_neg h1]
        have hgv2 : gVal (next v) = (f (next u) : ℕ) + 4 := by
          dsimp only [gVal]
          rw [dif_neg (show (next v).1.1 ≠ 0 from h0), dif_neg (show (next v).1.1 ≠ 1 from h1), hnext_eq]
        omega
  rcases hcase v₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨u₁, _, _, _⟩ <;>
  rcases hcase v₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨u₂, _, _, _⟩
  all_goals try (have := (f u₁).2; have := (f (next u₁)).2; omega)
  all_goals try (have := (f u₂).2; have := (f (next u₂)).2; omega)
  all_goals try omega
  all_goals try exact vert_ext (by omega) (by omega)
  · have hu : u₁ = u₂ := hf_inj (by linarith)
    subst hu; exact vert_ext (by omega) (by omega)

-- ============================================================================
-- 2.3. Master Even-Cycle Stripping & Odd-Core Reduction
-- ============================================================================

private lemma hasCycleGDL_nil : HasCycleGDL [] := by
  let f : Vert [] ≃ Fin ([] : List ℕ).sum :=
    { toFun := fun v => Fin.elim0 v.1
      invFun := fun i => Fin.elim0 i
      left_inv := fun v => Fin.elim0 v.1
      right_inv := fun i => Fin.elim0 i }
  exact ⟨f, fun v => Fin.elim0 v.1⟩

private lemma add_evens {base evs : List ℕ}
    (hevs : ∀ k ∈ evs, k = 2 ∨ (6 ≤ k ∧ k % 2 = 0))
    (hG : HasCycleGDL base) : HasCycleGDL (evs ++ base) := by
  induction evs with
  | nil => simpa using hG
  | cons a tl ih =>
    have ha := hevs a List.mem_cons_self
    have htl : ∀ k ∈ tl, k = 2 ∨ (6 ≤ k ∧ k % 2 = 0) :=
      fun k hk => hevs k (List.mem_cons_of_mem a hk)
    have hrec := ih htl
    have h1 : a / 2 = 1 ∨ 3 ≤ a / 2 := by omega
    have h2 : 2 * (a / 2) = a := by omega
    rw [List.cons_append, ← h2]
    exact add_even_cycle (a / 2) h1 hrec

private lemma add_c4_pairs {base : List ℕ} (q : ℕ) (hG : HasCycleGDL base) :
    HasCycleGDL (List.replicate (2 * q) 4 ++ base) := by
  induction q with
  | zero => simpa using hG
  | succ q ih =>
    have hrep : List.replicate (2 * (q + 1)) 4 = 4 :: 4 :: List.replicate (2 * q) 4 := by
      have : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ]
    rw [hrep, List.cons_append, List.cons_append]
    exact add_two_c4 ih

private lemma split_cycles (ks : List ℕ) (hge2 : ∀ k ∈ ks, 2 ≤ k) :
    ∃ (e2 e4 t3 : ℕ) (ev6 odd5 : List ℕ),
      (∀ k ∈ ev6, 6 ≤ k ∧ k % 2 = 0) ∧
      (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) ∧
      ks.Perm (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5) := by
  induction ks with
  | nil =>
    exact ⟨0, 0, 0, [], [], by simp, by simp, by simp⟩
  | cons a tl ih =>
    have ha := hge2 a List.mem_cons_self
    have htl : ∀ k ∈ tl, 2 ≤ k := fun k hk => hge2 k (List.mem_cons_of_mem a hk)
    rcases ih htl with ⟨e2, e4, t3, ev6, odd5, hev6, hodd5, hperm⟩
    by_cases h2 : a = 2
    · subst h2
      refine ⟨e2 + 1, e4, t3, ev6, odd5, hev6, hodd5, ?_⟩
      simpa [List.replicate_succ, List.append_assoc] using hperm.cons 2
    · by_cases h4 : a = 4
      · subst h4
        refine ⟨e2, e4 + 1, t3, ev6, odd5, hev6, hodd5, ?_⟩
        have h1 : (4 :: tl).Perm (4 :: (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5)) :=
          hperm.cons 4
        have h2p : (4 :: (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5)).Perm
            (List.replicate e2 2 ++ ev6 ++ List.replicate (e4 + 1) 4 ++ List.replicate t3 3 ++ odd5) := by
          rw [List.replicate_succ]
          simp only [List.append_assoc]
          exact List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)
        exact h1.trans h2p
      · by_cases hev : a % 2 = 0
        · refine ⟨e2, e4, t3, a :: ev6, odd5, ?_, hodd5, ?_⟩
          · intro k hk
            rcases List.mem_cons.mp hk with rfl | hk'
            · omega
            · exact hev6 k hk'
          · have h1 := hperm.cons a
            have h2p : (a :: (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5)).Perm
                (List.replicate e2 2 ++ (a :: ev6) ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5) := by
              simp only [List.append_assoc]
              exact List.perm_middle.symm
            exact h1.trans h2p
        · by_cases h3 : a = 3
          · subst h3
            refine ⟨e2, e4, t3 + 1, ev6, odd5, hev6, hodd5, ?_⟩
            have h1 := hperm.cons 3
            have h2p : (3 :: (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5)).Perm
                (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate (t3 + 1) 3 ++ odd5) := by
              rw [List.replicate_succ]
              simp only [List.append_assoc]
              exact List.perm_middle.symm.trans (List.Perm.append_left _ (List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)))
            exact h1.trans h2p
          · refine ⟨e2, e4, t3, ev6, a :: odd5, hev6, ?_, ?_⟩
            · intro k hk
              rcases List.mem_cons.mp hk with rfl | hk'
              · omega
              · exact hodd5 k hk'
            · have h1 := hperm.cons a
              have h2p : (a :: (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ odd5)).Perm
                  (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate t3 3 ++ (a :: odd5)) := by
                exact List.perm_middle.symm
              exact h1.trans h2p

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

private lemma lengthen_odds5 {ks_free odds5 : List ℕ}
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

private lemma reduce_to_odd_core
    (hbase_4       : HasCycleGDL [4])
    (hbase_223     : HasCycleGDL [2, 2, 3])
    (hbase_443     : HasCycleGDL [4, 4, 3])
    (hbase_u_3_6   : HasStateU [3] [6])
    (hbase_33      : HasCycleGDL [3, 3])
    (hbase_333     : HasCycleGDL [3, 3, 3])
    (hbase_43      : HasCycleGDL [4, 3])
    (hbase_433     : HasCycleGDL [4, 3, 3])
    (hbase_4333    : HasCycleGDL [4, 3, 3, 3])
    (hbase_u_5     : HasStateU [] [5])
    (hbase_u_3_5   : HasStateU [3] [5])
    (hbase_u_33_5  : HasStateU [3, 3] [5])
    (hbase_u_55    : HasStateU [] [5, 5])
    (hbase_u_3_55  : HasStateU [3] [5, 5])
    (hbase_u_555   : HasStateU [] [5, 5, 5])
    (hbase_u_4_5   : HasStateU [4] [5])
    (hbase_u_43_5  : HasStateU [4, 3] [5])
    (hbase_u_433_5 : HasStateU [4, 3, 3] [5])
    (hbase_u_4_55  : HasStateU [4] [5, 5])
    (hbase_u_43_55 : HasStateU [4, 3] [5, 5])
    (hbase_u_4_555 : HasStateU [4] [5, 5, 5])
    (hcore1_odd : ∀ t3 (odd5 : List ℕ), (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) →
      4 ≤ t3 + odd5.length → HasCycleGDL (List.replicate t3 3 ++ odd5))
    (hcore2_odd : ∀ t3 (odd5 : List ℕ), (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) →
      4 ≤ t3 + odd5.length → HasCycleGDL (4 :: (List.replicate t3 3 ++ odd5)))
    (ks : List ℕ) (hge2 : ∀ k ∈ ks, 2 ≤ k)
    (hne : ¬ ((ks : Multiset ℕ) = {3} ∨ (ks : Multiset ℕ) = {2, 3})) :
    HasCycleGDL ks := by
  rcases split_cycles ks hge2 with ⟨e2, e4, t3, ev6, odd5, hev6, hodd5, hperm⟩
  have hev_all : ∀ k ∈ List.replicate e2 2 ++ ev6, k = 2 ∨ (6 ≤ k ∧ k % 2 = 0) := by
    intro k hk
    rcases List.mem_append.mp hk with h1 | h2
    · left; exact (List.mem_replicate.mp h1).2
    · right; exact hev6 k h2
  let q := e4 / 2
  by_cases hrem4 : e4 % 2 = 1
  · -- Odd number of C_4s: keep one 4 in the core!
    have he4_eq : e4 = 2 * q + 1 := by omega
    have hcore : HasCycleGDL (4 :: (List.replicate t3 3 ++ odd5)) := by
      let r := odd5.length
      by_cases hbig : 4 ≤ t3 + r
      · exact hcore2_odd t3 odd5 hodd5 hbig
      · match hlen : odd5.length with
        | 0 =>
          have hnil : odd5 = [] := List.eq_nil_of_length_eq_zero hlen
          subst hnil
          match t3 with
          | 0 => simpa using hbase_4
          | 1 => simpa using hbase_43
          | 2 => simpa using hbase_433
          | 3 => simpa using hbase_4333
          | n + 4 => omega
        | 1 =>
          have hU : HasStateU (4 :: List.replicate t3 3) (List.replicate odd5.length 5) := by
            rw [hlen]
            match t3 with
            | 0 => exact hbase_u_4_5
            | 1 => exact hbase_u_43_5
            | 2 => exact hbase_u_433_5
            | n + 3 => omega
          exact lengthen_odds5 hodd5 hU
        | 2 =>
          have hU : HasStateU (4 :: List.replicate t3 3) (List.replicate odd5.length 5) := by
            rw [hlen]
            match t3 with
            | 0 => exact hbase_u_4_55
            | 1 => exact hbase_u_43_55
            | n + 2 => omega
          exact lengthen_odds5 hodd5 hU
        | 3 =>
          have hU : HasStateU (4 :: List.replicate t3 3) (List.replicate odd5.length 5) := by
            rw [hlen]
            match t3 with
            | 0 => exact hbase_u_4_555
            | n + 1 => omega
          exact lengthen_odds5 hodd5 hU
        | n + 4 => omega
    have h1 := add_c4_pairs q hcore
    have h2 := add_evens hev_all h1
    have hperm2 : ((List.replicate e2 2 ++ ev6) ++ (List.replicate (2 * q) 4 ++ (4 :: (List.replicate t3 3 ++ odd5)))).Perm ks := by
      have hp : (List.replicate (2 * q) 4 ++ (4 :: (List.replicate t3 3 ++ odd5))).Perm
          (List.replicate e4 4 ++ (List.replicate t3 3 ++ odd5)) := by
        rw [he4_eq, List.replicate_succ]
        simp only [List.cons_append]
        exact List.perm_middle (l₁ := List.replicate (2 * q) 4) (a := 4) (l₂ := List.replicate t3 3 ++ odd5)
      have hp2 := List.Perm.append_left (List.replicate e2 2 ++ ev6) hp
      simp only [List.append_assoc] at hp2 hperm ⊢
      exact hp2.trans hperm.symm
    exact hasCycleGDL_of_perm hperm2 h2
  · -- Even number of C_4s: no 4 in the core!
    have he4_eq : e4 = 2 * q := by omega
    by_cases hspecial : t3 = 1 ∧ odd5.length = 0
    · rcases hspecial with ⟨ht3, hr0⟩
      have hnil : odd5 = [] := List.eq_nil_of_length_eq_zero hr0
      subst ht3; subst hnil
      by_cases he2_big : 2 ≤ e2
      · have hbase := hbase_223
        have h1 := add_c4_pairs q hbase
        have hev_rem : ∀ k ∈ List.replicate (e2 - 2) 2 ++ ev6, k = 2 ∨ (6 ≤ k ∧ k % 2 = 0) := by
          intro k hk
          rcases List.mem_append.mp hk with h1' | h2'
          · left; exact (List.mem_replicate.mp h1').2
          · right; exact hev6 k h2'
        have h2 := add_evens hev_rem h1
        have hp : ((List.replicate (e2 - 2) 2 ++ ev6) ++ (List.replicate (2 * q) 4 ++ [2, 2, 3])).Perm ks := by
          have hrep2 : (List.replicate e2 2).Perm (List.replicate (e2 - 2) 2 ++ [2, 2]) := by
            have : e2 = (e2 - 2) + 2 := by omega
            conv_lhs => rw [this, List.replicate_add]
            rfl
          have hgoal : (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate 1 3 ++ []).Perm
              ((List.replicate (e2 - 2) 2 ++ ev6) ++ (List.replicate (2 * q) 4 ++ [2, 2, 3])) := by
            rw [he4_eq]
            simp only [List.append_nil, List.replicate_one, List.append_assoc]
            have ha := List.Perm.append_right (ev6 ++ List.replicate (2 * q) 4 ++ [3]) hrep2
            simp only [List.append_assoc] at ha
            refine ha.trans (List.Perm.append_left (List.replicate (e2 - 2) 2) ?_)
            have hs1 := List.perm_append_comm (l₁ := [2, 2]) (l₂ := ev6 ++ List.replicate (2 * q) 4)
            have hs2 := List.Perm.append_right [3] hs1
            simpa [List.append_assoc] using hs2
          exact hgoal.symm.trans hperm.symm
        exact hasCycleGDL_of_perm hp h2
      · by_cases hq_pos : 1 ≤ q
        · have h1 := add_c4_pairs (q - 1) hbase_443
          have h2 := add_evens hev_all h1
          have hp : ((List.replicate e2 2 ++ ev6) ++ (List.replicate (2 * (q - 1)) 4 ++ [4, 4, 3])).Perm ks := by
            have hrep4 : List.replicate e4 4 = List.replicate (2 * (q - 1)) 4 ++ [4, 4] := by
              have : e4 = 2 * (q - 1) + 2 := by omega
              rw [this, List.replicate_add]; rfl
            have hgoal : (List.replicate e2 2 ++ ev6 ++ List.replicate e4 4 ++ List.replicate 1 3 ++ []).Perm
                ((List.replicate e2 2 ++ ev6) ++ (List.replicate (2 * (q - 1)) 4 ++ [4, 4, 3])) := by
              rw [hrep4]; simp
            exact hgoal.symm.trans hperm.symm
          exact hasCycleGDL_of_perm hp h2
        · cases ev6 with
          | nil =>
            exfalso
            have hq0 : q = 0 := by omega
            have he40 : e4 = 0 := by omega
            rw [he40] at hperm
            by_cases he20 : e2 = 0
            · rw [he20] at hperm
              simp only [List.replicate_zero, List.nil_append, List.append_nil, List.replicate_one] at hperm
              exact hne (Or.inl (Quotient.sound hperm))
            · have he21 : e2 = 1 := by omega
              rw [he21] at hperm
              simp only [List.replicate_zero, List.replicate_one, List.append_nil] at hperm
              exact hne (Or.inr (Quotient.sound hperm))
          | cons m ev6' =>
            have hm : 6 ≤ m ∧ m % 2 = 0 := hev6 m List.mem_cons_self
            have h3m : HasCycleGDL [3, m] := by
              have hlen := theorem_u_lengthen ((m - 6) / 2) [3] [6] [(m - 6) / 2]
                (by simp) (by simp) (by simp) hbase_u_3_6
              have hm_eq : 6 + 2 * ((m - 6) / 2) = m := by omega
              simpa [hm_eq] using hlen
            have h1 := add_c4_pairs q h3m
            have hev_rem : ∀ k ∈ List.replicate e2 2 ++ ev6', k = 2 ∨ (6 ≤ k ∧ k % 2 = 0) := by
              intro k hk
              rcases List.mem_append.mp hk with h1' | h2'
              · left; exact (List.mem_replicate.mp h1').2
              · right; exact hev6 k (List.mem_cons_of_mem m h2')
            have h2 := add_evens hev_rem h1
            have hp : ((List.replicate e2 2 ++ ev6') ++ (List.replicate (2 * q) 4 ++ [3, m])).Perm ks := by
              have hgoal : (List.replicate e2 2 ++ (m :: ev6') ++ List.replicate e4 4 ++ List.replicate 1 3 ++ []).Perm
                  ((List.replicate e2 2 ++ ev6') ++ (List.replicate (2 * q) 4 ++ [3, m])) := by
                rw [he4_eq]
                simp only [List.append_nil, List.replicate_one, List.append_assoc]
                refine List.Perm.append_left (List.replicate e2 2) ?_
                have h1p : (m :: (ev6' ++ (List.replicate (2 * q) 4 ++ [3]))).Perm
                    ((ev6' ++ (List.replicate (2 * q) 4 ++ [3])) ++ [m]) :=
                  (List.perm_append_singleton m _).symm
                simpa [List.append_assoc] using h1p
              exact hgoal.symm.trans hperm.symm
            exact hasCycleGDL_of_perm hp h2
    · -- Regular Case I core (not `t3 = 1 ∧ r = 0`)
      have hcore : HasCycleGDL (List.replicate t3 3 ++ odd5) := by
        let r := odd5.length
        by_cases hbig : 4 ≤ t3 + r
        · exact hcore1_odd t3 odd5 hodd5 hbig
        · match hlen : odd5.length with
          | 0 =>
            have hnil : odd5 = [] := List.eq_nil_of_length_eq_zero hlen
            subst hnil
            match t3 with
            | 0 => simpa using hasCycleGDL_nil
            | 1 => exact False.elim (hspecial ⟨rfl, hlen⟩)
            | 2 => simpa using hbase_33
            | 3 => simpa using hbase_333
            | n + 4 => omega
          | 1 =>
            have hU : HasStateU (List.replicate t3 3) (List.replicate odd5.length 5) := by
              rw [hlen]
              match t3 with
              | 0 => exact hbase_u_5
              | 1 => exact hbase_u_3_5
              | 2 => exact hbase_u_33_5
              | n + 3 => omega
            exact lengthen_odds5 hodd5 hU
          | 2 =>
            have hU : HasStateU (List.replicate t3 3) (List.replicate odd5.length 5) := by
              rw [hlen]
              match t3 with
              | 0 => exact hbase_u_55
              | 1 => exact hbase_u_3_55
              | n + 2 => omega
            exact lengthen_odds5 hodd5 hU
          | 3 =>
            have hU : HasStateU (List.replicate t3 3) (List.replicate odd5.length 5) := by
              rw [hlen]
              match t3 with
              | 0 => exact hbase_u_555
              | n + 1 => omega
            exact lengthen_odds5 hodd5 hU
          | n + 4 => omega
      have h1 := add_c4_pairs q hcore
      have h2 := add_evens hev_all h1
      have hp : ((List.replicate e2 2 ++ ev6) ++ (List.replicate (2 * q) 4 ++ (List.replicate t3 3 ++ odd5))).Perm ks := by
        rw [← he4_eq]
        simpa [List.append_assoc] using hperm.symm
      exact hasCycleGDL_of_perm hp h2

private lemma hbase_4 : HasCycleGDL [4] := hasCycleGDL_of_verifyTableBool [4] [[0,2,3,1]] (by decide) (by decide)
private lemma hbase_223 : HasCycleGDL [2,2,3] := hasCycleGDL_of_verifyTableBool [2,2,3] [[0,5],[2,6],[1,3,4]] (by decide) (by decide)
private lemma hbase_443 : HasCycleGDL [4,4,3] := hasCycleGDL_of_verifyTableBool [4,4,3] [[0,5,6,9],[1,3,7,2],[4,10,8]] (by decide) (by decide)
private lemma hbase_u_3_6 : HasStateU [3] [6] := hasStateU_of_verifyTableUBool [3] [6] [[2,8,3],[0,7,1,5,6,4]] (by decide) (by decide)
private lemma hbase_33 : HasCycleGDL [3,3] := hasCycleGDL_of_verifyTableBool [3,3] [[0,1,3],[2,5,4]] (by decide) (by decide)
private lemma hbase_333 : HasCycleGDL [3,3,3] := hasCycleGDL_of_verifyTableBool [3,3,3] [[0,2,8],[1,5,4],[3,6,7]] (by decide) (by decide)
private lemma hbase_43 : HasCycleGDL [4,3] := hasCycleGDL_of_verifyTableBool [4,3] [[1,3,6,2],[0,4,5]] (by decide) (by decide)
private lemma hbase_433 : HasCycleGDL [4,3,3] := hasCycleGDL_of_verifyTableBool [4,3,3] [[0,4,5,8],[1,9,3],[2,7,6]] (by decide) (by decide)
private lemma hbase_4333 : HasCycleGDL [4,3,3,3] := hasCycleGDL_of_verifyTableBool [4,3,3,3] [[3,10,5,9],[0,11,2],[1,6,12],[4,7,8]] (by decide) (by decide)
private lemma hbase_u_5 : HasStateU [] [5] := hasStateU_of_verifyTableUBool [] [5] [[0,3,1,2,4]] (by decide) (by decide)
private lemma hbase_u_3_5 : HasStateU [3] [5] := hasStateU_of_verifyTableUBool [3] [5] [[2,3,5],[0,6,4,7,1]] (by decide) (by decide)
private lemma hbase_u_33_5 : HasStateU [3,3] [5] := hasStateU_of_verifyTableUBool [3,3] [5] [[1,6,10],[2,3,5],[0,9,8,4,7]] (by decide) (by decide)
private lemma hbase_u_55 : HasStateU [] [5,5] := hasStateU_of_verifyTableUBool [] [5,5] [[0,8,5,9,2],[1,7,3,4,6]] (by decide) (by decide)
private lemma hbase_u_3_55 : HasStateU [3] [5,5] := hasStateU_of_verifyTableUBool [3] [5,5] [[5,6,8],[0,11,9,12,4],[1,10,3,7,2]] (by decide) (by decide)
private lemma hbase_u_555 : HasStateU [] [5,5,5] := hasStateU_of_verifyTableUBool [] [5,5,5] [[0,13,10,14,5],[1,12,6,8,9],[2,11,4,7,3]] (by decide) (by decide)
private lemma hbase_u_4_5 : HasStateU [4] [5] := hasStateU_of_verifyTableUBool [4] [5] [[3,8,4,6],[0,7,1,2,5]] (by decide) (by decide)
private lemma hbase_u_43_5 : HasStateU [4,3] [5] := hasStateU_of_verifyTableUBool [4,3] [5] [[2,11,8,4],[1,7,6],[0,10,3,5,9]] (by decide) (by decide)
private lemma hbase_u_433_5 : HasStateU [4,3,3] [5] := hasStateU_of_verifyTableUBool [4,3,3] [5] [[1,10,6,12],[2,4,11],[8,9,14],[0,13,3,7,5]] (by decide) (by decide)
private lemma hbase_u_4_55 : HasStateU [4] [5,5] := hasStateU_of_verifyTableUBool [4] [5,5] [[3,6,10,5],[0,12,13,7,4],[1,11,2,9,8]] (by decide) (by decide)
private lemma hbase_u_43_55 : HasStateU [4,3] [5,5] := hasStateU_of_verifyTableUBool [4,3] [5,5] [[2,12,7,16],[3,9,10],[0,15,4,8,6],[1,14,11,13,5]] (by decide) (by decide)
private lemma hbase_u_4_555 : HasStateU [4] [5,5,5] := hasStateU_of_verifyTableUBool [4] [5,5,5] [[6,9,13,14],[0,17,5,4,18],[1,16,10,7,12],[2,15,8,3,11]] (by decide) (by decide)

lemma theorem_u_lengthen_gdl (N : ℕ) (ks_free ks_act es : List ℕ)
    (hsum : es.sum ≤ N) (hlen : es.length = ks_act.length) (hpw : es.Pairwise (· ≥ ·))
    (h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i])
    (f : OMA.S_arxiv_1908_11300.Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum)
    (hinj : Function.Injective fun v => ((f (OMA.S_arxiv_1908_11300.next v) : ℕ) : ℤ) - (f v : ℕ))
    (hact : ∀ i : Fin ks_act.length,
      let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
      have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
        simpa [idx, List.getElem_append_right] using h2 i
      (f ⟨idx, ⟨0, by omega⟩⟩ : ℕ) = i.1 ∧
      (f ⟨idx, ⟨1, by omega⟩⟩ : ℕ) = (ks_free ++ ks_act).sum - 2 - i.1) :
    OMA.S_arxiv_1908_11300.HasGDL (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) :=
  (hasCycleGDL_iff_hasGDL _).mp (theorem_u_lengthen N ks_free ks_act es hsum hlen hpw ⟨h2, f, hinj, hact⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1908_11300.main := by
  intro h1 h2 h3 h4 ks hge2
  have hC1 : ∀ n : ℕ, 2 ≤ n → OMA.S_arxiv_1908_11300.HasGDL (List.replicate n 3) := by
    intro n hn
    match n with
    | 0 | 1 => omega
    | 2 => exact (hasCycleGDL_iff_hasGDL [3, 3]).mp hbase_33
    | 3 => exact (hasCycleGDL_iff_hasGDL [3, 3, 3]).mp hbase_333
    | m + 4 =>
      simpa using h1 false (m + 4) [] (by simp) (by simp) (Or.inl rfl)
  have hC2 : ∀ n : ℕ, 1 ≤ n → OMA.S_arxiv_1908_11300.HasGDL (4 :: List.replicate n 3) := by
    intro n hn
    match n with
    | 0 => omega
    | 1 => exact (hasCycleGDL_iff_hasGDL [4, 3]).mp hbase_43
    | 2 => exact (hasCycleGDL_iff_hasGDL [4, 3, 3]).mp hbase_433
    | 3 => exact (hasCycleGDL_iff_hasGDL [4, 3, 3, 3]).mp hbase_4333
    | m + 4 =>
      simpa using h1 true (m + 4) [] (by simp) (by simp) (Or.inl rfl)
  have hcore : ∀ (c4 : Bool) (t3 : ℕ) (odd5 : List ℕ),
      (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) → 4 ≤ t3 + odd5.length →
      HasCycleGDL (if c4 then 4 :: (List.replicate t3 3 ++ odd5) else List.replicate t3 3 ++ odd5) := by
    intro c4 t3 odd5 hodd hbig
    rw [hasCycleGDL_iff_hasGDL]
    by_cases hnil : odd5 = []
    · exact h1 c4 t3 odd5 hodd hbig (Or.inl hnil)
    · have hr1 : 1 ≤ odd5.length := by cases odd5 with | nil => exact absurd rfl hnil | cons _ _ => simp
      by_cases hrc : (let p := (if c4 then [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
              else [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)]).getD ((t3 + odd5.length) % 12) (74, 36)
    p.1 ≤ t3 + odd5.length ∧ odd5.length + p.2 ≤ t3)
      · exact h1 c4 t3 odd5 hodd hbig (Or.inr hrc)
      · by_cases hsw : (c4 = false ∧ t3 = 1 ∧ 24 ≤ odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32)
        · rcases hsw with ⟨rfl, rfl, h24, h28, h32⟩
          simpa using h2 odd5 hodd h24 h28 h32
        · match hr : odd5.length % 12 with
        | 0 => exact h3 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inl hr) hrc hsw
        | 2 => exact h3 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inl hr)) hrc hsw
        | 5 => exact h3 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inl hr))) hrc hsw
        | 7 => exact h3 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inr (Or.inl hr)))) hrc hsw
        | 9 => exact h3 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))) hrc hsw
        | 11 => exact h3 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))) hrc hsw
        | 1 => exact h4 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inl hr) hrc hsw
        | 3 => exact h4 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inl hr)) hrc hsw
        | 4 => exact h4 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inl hr))) hrc hsw
        | 6 => exact h4 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inr (Or.inl hr)))) hrc hsw
        | 8 => exact h4 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))) hrc hsw
        | 10 => exact h4 hC1 hC2 c4 t3 odd5 hodd hbig hr1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))) hrc hsw
          | _ + 12 => omega
  have hcore1 : ∀ t3 (odd5 : List ℕ), (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) →
      4 ≤ t3 + odd5.length → HasCycleGDL (List.replicate t3 3 ++ odd5) :=
    fun t3 odd5 hodd hbig => by simpa using hcore false t3 odd5 hodd hbig
  have hcore2 : ∀ t3 (odd5 : List ℕ), (∀ k ∈ odd5, 5 ≤ k ∧ k % 2 = 1) →
      4 ≤ t3 + odd5.length → HasCycleGDL (4 :: (List.replicate t3 3 ++ odd5)) :=
    fun t3 odd5 hodd hbig => by simpa using hcore true t3 odd5 hodd hbig
  constructor
  · intro hG hbad
    rw [← hasCycleGDL_iff_hasGDL] at hG
    rcases hbad with h3 | h23
    · exact not_hasCycleGDL_3 (hasCycleGDL_of_perm (Multiset.coe_eq_coe.mp h3) hG)
    · exact not_hasCycleGDL_2_3 (hasCycleGDL_of_perm (Multiset.coe_eq_coe.mp h23) hG)
  · intro hne
    rw [← hasCycleGDL_iff_hasGDL]
    exact reduce_to_odd_core hbase_4 hbase_223 hbase_443 hbase_u_3_6
      hbase_33 hbase_333 hbase_43 hbase_433 hbase_4333
      hbase_u_5 hbase_u_3_5 hbase_u_33_5 hbase_u_55 hbase_u_3_55 hbase_u_555
      hbase_u_4_5 hbase_u_43_5 hbase_u_433_5 hbase_u_4_55 hbase_u_43_55 hbase_u_4_555
      hcore1 hcore2 ks hge2 hne

end

end OMA.R_arxiv_1908_11300_R2
