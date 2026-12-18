import Init

/-!
A Mathlib-free formal companion for deterministic shuffle.  The structural
statements work for arbitrary row and column types; the final certificate
instantiates the same three letters on a four-by-four board.
-/

namespace ShuffleCore

abbrev Board (R C : Type) := R → C → Prop

def Sub {R C : Type} (S T : Board R C) : Prop :=
  ∀ r c, S r c → T r c

def step {R C : Type} (f : R → R) (g : C → C) (S : Board R C) : Board R C :=
  fun r c => (∃ i, f i = r ∧ S i c) ∨ (∃ j, g j = c ∧ S r j)

def admissible {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) : Board R C :=
  fun r c => T (f r) c ∧ T r (g c)

def rowCover {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (r : R) (c : C) : Prop :=
  ∃ k, f k = r ∧ T k (g c)

def colCover {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (r : R) (c : C) : Prop :=
  ∃ l, g l = c ∧ T (f r) l

def uncovered {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (r : R) (c : C) : Prop :=
  T r c ∧ (∀ k, f k = r → ¬ T k (g c)) ∧ (∀ l, g l = c → ¬ T (f r) l)

theorem step_mono {R C : Type} (f : R → R) (g : C → C)
    {S T : Board R C} (h : Sub S T) : Sub (step f g S) (step f g T) := by
  intro r c ht
  rcases ht with ⟨k, hk, hs⟩ | ⟨l, hl, hs⟩
  · exact Or.inl ⟨k, hk, h k c hs⟩
  · exact Or.inr ⟨l, hl, h r l hs⟩

/-- A board maps into a target exactly when all its cells are admissible. -/
theorem step_subset_iff {R C : Type} (f : R → R) (g : C → C)
    (S T : Board R C) : Sub (step f g S) T ↔ Sub S (admissible f g T) := by
  constructor
  · intro h r c hrc
    exact ⟨h (f r) c (Or.inl ⟨r, rfl, hrc⟩), h r (g c) (Or.inr ⟨c, rfl, hrc⟩)⟩
  · intro h r c ht
    rcases ht with ⟨k, hk, hs⟩ | ⟨l, hl, hs⟩
    · have h' := (h k c hs).1
      rwa [hk] at h'
    · have h' := (h r l hs).2
      rwa [hl] at h'

theorem step_admissible_sub {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) : Sub (step f g (admissible f g T)) T :=
  (step_subset_iff f g (admissible f g T) T).2 (fun _ _ h => h)

/-- The maximal admissible source is a predecessor whenever one exists. -/
theorem one_step_iff_largest_source {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) :
    (∃ S, step f g S = T) ↔ step f g (admissible f g T) = T := by
  constructor
  · intro h
    rcases h with ⟨S, hS⟩
    have hsub : Sub (step f g S) T := by
      rw [hS]
      exact fun _ _ ht => ht
    have hmono := step_mono f g ((step_subset_iff f g S T).1 hsub)
    funext r c
    apply propext
    constructor
    · exact step_admissible_sub f g T r c
    · intro ht
      apply hmono r c
      rwa [hS]
  · intro h
    exact ⟨admissible f g T, h⟩

theorem admissible_image_iff_cover {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (r : R) (c : C) (ht : T r c) :
    step f g (admissible f g T) r c ↔ rowCover f g T r c ∨ colCover f g T r c := by
  constructor
  · intro hs
    rcases hs with ⟨k, hk, hp⟩ | ⟨l, hl, hp⟩
    · exact Or.inl ⟨k, hk, hp.2⟩
    · exact Or.inr ⟨l, hl, hp.1⟩
  · intro hs
    rcases hs with ⟨k, hk, hp⟩ | ⟨l, hl, hp⟩
    · exact Or.inl ⟨k, hk, ⟨by rwa [hk], hp⟩⟩
    · exact Or.inr ⟨l, hl, ⟨hp, by rwa [hl]⟩⟩

/-- Exact, local characterization of an incoming edge in the subset automaton. -/
theorem one_step_iff_every_cell_covered {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) :
    (∃ S, step f g S = T) ↔
      ∀ r c, T r c → rowCover f g T r c ∨ colCover f g T r c := by
  rw [one_step_iff_largest_source]
  constructor
  · intro h r c ht
    apply (admissible_image_iff_cover f g T r c ht).1
    rwa [h]
  · intro h
    funext r c
    apply propext
    exact ⟨step_admissible_sub f g T r c, fun ht =>
      (admissible_image_iff_cover f g T r c ht).2 (h r c ht)⟩

theorem uncovered_iff_cell_lost {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (r : R) (c : C) :
    uncovered f g T r c ↔ T r c ∧ ¬ step f g (admissible f g T) r c := by
  constructor
  · intro h
    refine ⟨h.1, fun hs => ?_⟩
    rcases (admissible_image_iff_cover f g T r c h.1).1 hs with
      ⟨k, hk, hp⟩ | ⟨l, hl, hp⟩
    · exact h.2.1 k hk hp
    · exact h.2.2 l hl hp
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro k hk hp
      exact h.2 ((admissible_image_iff_cover f g T r c h.1).2 (Or.inl ⟨k, hk, hp⟩))
    · intro l hl hp
      exact h.2 ((admissible_image_iff_cover f g T r c h.1).2 (Or.inr ⟨l, hl, hp⟩))

theorem no_predecessor_iff_uncovered_cell {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) :
    (¬ ∃ S, step f g S = T) ↔ ∃ r c, uncovered f g T r c := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  constructor
  · intro hn
    by_cases hex : ∃ r c, uncovered f g T r c
    · exact hex
    · exfalso
      apply hn
      apply (one_step_iff_every_cell_covered f g T).2
      intro r c ht
      by_cases hc : rowCover f g T r c ∨ colCover f g T r c
      · exact hc
      · exfalso
        apply hex
        exact ⟨r, c, ht, fun k hk hp => hc (Or.inl ⟨k, hk, hp⟩),
          fun l hl hp => hc (Or.inr ⟨l, hl, hp⟩)⟩
  · intro hex h
    rcases hex with ⟨r, c, ht, hr, hc⟩
    rcases (one_step_iff_every_cell_covered f g T).1 h r c ht with
      ⟨k, hk, hp⟩ | ⟨l, hl, hp⟩
    · exact hr k hk hp
    · exact hc l hl hp

theorem omitted_row_obstruction {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (r : R) (hmiss : ∀ i, f i ≠ r)
    (hpred : ∃ S, step f g S = T) :
    ∀ c, T r c → ∃ j, g j = c ∧ T (f r) j := by
  intro c hc
  rcases (one_step_iff_every_cell_covered f g T).1 hpred r c hc with hr | hl
  · rcases hr with ⟨i, hi, _⟩
    exact False.elim (hmiss i hi)
  · exact hl

theorem omitted_column_obstruction {R C : Type} (f : R → R) (g : C → C)
    (T : Board R C) (c : C) (hmiss : ∀ j, g j ≠ c)
    (hpred : ∃ S, step f g S = T) :
    ∀ r, T r c → ∃ i, f i = r ∧ T i (g c) := by
  intro r hr
  rcases (one_step_iff_every_cell_covered f g T).1 hpred r c hr with hi | hc
  · exact hi
  · rcases hc with ⟨j, hj, _⟩
    exact False.elim (hmiss j hj)

/-- A possible row-partner equals its target only if both coordinates are fixed. -/
theorem row_partner_is_target_only_if_fixed {R C : Type} (f : R → R) (g : C → C)
    {r k : R} {c : C} (hk : f k = r) (he : (k, g c) = (r, c)) : f r = r ∧ g c = c := by
  have hr : k = r := congrArg Prod.fst he
  exact ⟨hr ▸ hk, congrArg Prod.snd he⟩

theorem column_partner_is_target_only_if_fixed {R C : Type} (f : R → R) (g : C → C)
    {r : R} {c l : C} (hl : g l = c) (he : (f r, l) = (r, c)) : f r = r ∧ g c = c := by
  have hc : l = c := congrArg Prod.snd he
  exact ⟨congrArg Prod.fst he, hc ▸ hl⟩

/-- A row-partner cell cannot serve two targets when its column has at most one preimage. -/
theorem row_partner_used_at_most_once {R C : Type} (f : R → R) (g : C → C)
    {k r₁ r₂ : R} {d c₁ c₂ : C}
    (hu : ∀ x y, g x = d → g y = d → x = y)
    (hr₁ : f k = r₁) (hr₂ : f k = r₂)
    (hc₁ : g c₁ = d) (hc₂ : g c₂ = d) :
    (r₁, c₁) = (r₂, c₂) := by
  rw [← hr₁, ← hr₂, hu c₁ c₂ hc₁ hc₂]

theorem column_partner_used_at_most_once {R C : Type} (f : R → R) (g : C → C)
    {i r₁ r₂ : R} {l c₁ c₂ : C}
    (hu : ∀ x y, f x = i → f y = i → x = y)
    (hr₁ : f r₁ = i) (hr₂ : f r₂ = i)
    (hc₁ : g l = c₁) (hc₂ : g l = c₂) :
    (r₁, c₁) = (r₂, c₂) := by
  rw [← hc₁, ← hc₂, hu r₁ r₂ hr₁ hr₂]

/-- Letter P is a pure row reindexing after its two output columns are full. -/
theorem pure_row_step {R C : Type} (f : R → R) (g : C → C)
    (S : Board R C) (c₀ c₂ : C) (hg : ∀ j, g j = c₀ ∨ g j = c₂)
    (h₀ : ∀ i, S i c₀) (h₂ : ∀ i, S i c₂)
    (hf : ∀ r, ∃ i, f i = r) (r : R) (c : C) :
    step f g S r c ↔ ∃ i, f i = r ∧ S i c := by
  constructor
  · intro h
    rcases h with hi | ⟨j, hj, _⟩
    · exact hi
    · rcases hf r with ⟨i, hi⟩
      rcases hg j with h | h
      · exact ⟨i, hi, (hj.symm.trans h).symm ▸ h₀ i⟩
      · exact ⟨i, hi, (hj.symm.trans h).symm ▸ h₂ i⟩
  · exact Or.inl

/-- Letter Q is a pure column reindexing after row zero is full. -/
theorem pure_column_step {R C : Type} (g : C → C) (S : Board R C)
    (r₀ : R) (h₀ : ∀ j, S r₀ j) (hg : ∀ c, ∃ j, g j = c) (r : R) (c : C) :
    step (fun _ => r₀) g S r c ↔ ∃ j, g j = c ∧ S r j := by
  constructor
  · intro h
    rcases h with ⟨i, hi, _⟩ | hj
    · rcases hg c with ⟨j, hj⟩
      exact ⟨j, hj, hi ▸ h₀ j⟩
    · exact hj
  · exact Or.inr

def yRow {R : Type} [DecidableEq R] (r₀ r₁ r₂ r : R) : R :=
  if r = r₀ then r₂ else if r = r₁ then r₀ else r

def yCol {C : Type} [DecidableEq C] (c₀ c₁ c : C) : C :=
  if c = c₁ then c₀ else c

/-- Y tests the single source cell (r₁,c₁), with no full-row assumptions. -/
theorem y_acceptance_test {R C : Type} [DecidableEq R] [DecidableEq C]
    (S : Board R C) {r₀ r₁ r₂ : R} {c₀ c₁ : C}
    (hr₀₁ : r₀ ≠ r₁) (hr₀₂ : r₀ ≠ r₂) (hc₀₁ : c₀ ≠ c₁) :
    step (yRow r₀ r₁ r₂) (yCol c₀ c₁) S r₀ c₁ ↔ S r₁ c₁ := by
  constructor
  · intro h
    rcases h with ⟨i, hi, hs⟩ | ⟨j, hj, _⟩
    · by_cases hi₀ : i = r₀
      · rw [yRow, ite_eq_left hi₀] at hi
        exact False.elim (hr₀₂ hi.symm)
      · by_cases hi₁ : i = r₁
        · exact hi₁ ▸ hs
        · rw [yRow, ite_eq_right hi₀, ite_eq_right hi₁] at hi
          exact False.elim (hi₀ hi)
    · by_cases hj₁ : j = c₁
      · rw [yCol, ite_eq_left hj₁] at hj
        exact False.elim (hc₀₁ hj)
      · rw [yCol, ite_eq_right hj₁] at hj
        exact False.elim (hj₁ hj)
  · intro h
    exact Or.inl ⟨r₁, by simp [yRow, Ne.symm hr₀₁], h⟩

/-- Y deletes just (r₁,c₁) under the exact local fullness conditions. -/
theorem y_deletes_one {R C : Type} [DecidableEq R] [DecidableEq C]
    (S : Board R C) {r₀ r₁ r₂ : R} {c₀ c₁ : C}
    (hr₀₁ : r₀ ≠ r₁) (hr₁₂ : r₁ ≠ r₂) (hc₀₁ : c₀ ≠ c₁)
    (h₀ : ∀ c, S r₀ c) (h₂ : ∀ c, S r₂ c)
    (hc₀ : ∀ r, S r c₀) (h₁₁ : S r₁ c₁) (r : R) (c : C) :
    step (yRow r₀ r₁ r₂) (yCol c₀ c₁) S r c ↔
      S r c ∧ ¬ (r = r₁ ∧ c = c₁) := by
  constructor
  · intro h
    rcases h with ⟨i, hi, hs⟩ | ⟨j, hj, hs⟩
    · by_cases hi₀ : i = r₀
      · rw [yRow, ite_eq_left hi₀] at hi
        rw [← hi]
        exact ⟨h₂ c, fun he => hr₁₂ he.1.symm⟩
      · by_cases hi₁ : i = r₁
        · rw [yRow, ite_eq_right hi₀, ite_eq_left hi₁] at hi
          rw [← hi]
          exact ⟨h₀ c, fun he => hr₀₁ he.1⟩
        · rw [yRow, ite_eq_right hi₀, ite_eq_right hi₁] at hi
          rw [← hi]
          exact ⟨hs, fun he => hi₁ he.1⟩
    · by_cases hj₁ : j = c₁
      · rw [yCol, ite_eq_left hj₁] at hj
        rw [← hj]
        exact ⟨hc₀ r, fun he => hc₀₁ he.2⟩
      · rw [yCol, ite_eq_right hj₁] at hj
        rw [← hj]
        exact ⟨hs, fun he => hj₁ he.2⟩
  · intro h
    by_cases hc₁ : c = c₁
    · subst c
      have hr₁ : r ≠ r₁ := fun he => h.2 ⟨he, rfl⟩
      by_cases hr₀ : r = r₀
      · subst r
        exact Or.inl ⟨r₁, by simp [yRow, Ne.symm hr₀₁], h₁₁⟩
      · exact Or.inl ⟨r, by simp [yRow, hr₀, hr₁], h.1⟩
    · exact Or.inr ⟨c, by simp [yCol, hc₁], h.1⟩

namespace FourByFour

inductive Letter where
  | p | q | y
  deriving DecidableEq

open Letter

def cycle (i : Nat) : Nat := if i = 0 then 0 else 1 + i % 3

def rowMap : Letter → Nat → Nat
  | p => cycle
  | q => fun _ => 0
  | y => yRow 0 1 2

def colMap : Letter → Nat → Nat
  | p => fun j => if j = 0 then 2 else 0
  | q => cycle
  | y => yCol 0 1

/-- Bit number 4i+j is cell (i,j). -/
def stepMask (s : Nat) (a : Letter) : Nat :=
  (List.range 16).foldl (fun out k =>
    if s.testBit k then
      let i := k / 4
      let j := k % 4
      (out.lor (2 ^ (4 * rowMap a i + j))).lor (2 ^ (4 * i + colMap a j))
    else out) 0

def read (s : Nat) (w : List Letter) : Nat := w.foldl stepMask s

def accepts (s : Nat) (w : List Letter) : Bool := (read s w).testBit 1

def toOne (i : Nat) : Nat := (4 - i) % 3

def toTwo (j : Nat) : Nat := (5 - j) % 3

def fillColumn (j : Nat) : List Letter :=
  List.replicate (toTwo j) q ++ [p] ++ List.replicate ((3 - toTwo j) % 3) q

def fullWord : List Letter :=
  [p,q,q,y,q,p,p,p] ++ fillColumn 1 ++ fillColumn 2 ++ fillColumn 3

def probe (r c : Nat) : List Letter :=
  List.replicate (toOne r) p ++ List.replicate (toOne c) q ++ [y]

def erase (r c : Nat) : List Letter :=
  probe r c ++ List.replicate ((3 - toOne c) % 3) q ++
    List.replicate ((3 - toOne r) % 3) p

def whenBit (k i : Nat) (w : List Letter) : List Letter := if k.testBit i then w else []

def witnessWord (k : Nat) : List Letter :=
  fullWord ++ whenBit k 0 (erase 1 1) ++ whenBit k 1 (erase 1 3) ++
    whenBit k 2 (erase 2 1) ++ whenBit k 3 (erase 2 3)

def bitWeight (k i w : Nat) : Nat := if k.testBit i then w else 0

def target (k : Nat) : Nat :=
  65535 - (bitWeight k 0 32 + bitWeight k 1 128 +
    bitWeight k 2 512 + bitWeight k 3 2048)

def response (s r c : Nat) : Nat := if accepts s (probe r c) then 1 else 0

def signature (s : Nat) : Nat :=
  response s 1 1 + 2 * response s 1 3 + 4 * response s 2 1 + 8 * response s 2 3

set_option maxRecDepth 8192

theorem full_reached : read 1 fullWord = 65535 := by decide

/-- Sixteen explicitly reached boards, each with a certified response signature. -/
theorem four_by_four_certificate :
    ∀ tag : Fin 16,
      read 1 (witnessWord tag.val) = target tag.val ∧
        signature (target tag.val) = 15 - tag.val := by decide

theorem four_by_four_targets_distinct {a b : Fin 16} (hne : a ≠ b) :
    target a.val ≠ target b.val := by
  intro he
  have hs : signature (target a.val) = signature (target b.val) := congrArg signature he
  rw [(four_by_four_certificate a).2, (four_by_four_certificate b).2] at hs
  have ha : a.val ≤ 15 := Nat.le_of_lt_succ a.isLt
  have hb : b.val ≤ 15 := Nat.le_of_lt_succ b.isLt
  have hsub := congrArg (15 - ·) hs
  change 15 - (15 - a.val) = 15 - (15 - b.val) at hsub
  rw [Nat.sub_sub_self ha, Nat.sub_sub_self hb] at hsub
  exact hne (Fin.eq_of_val_eq hsub)

/-- The same sixteen boards are pairwise distinguishable by ternary suffixes. -/
theorem four_by_four_separated {a b : Fin 16} (hne : a ≠ b) :
    ∃ w, accepts (target a.val) w ≠ accepts (target b.val) w := by
  by_cases h₁ : accepts (target a.val) (probe 1 1) = accepts (target b.val) (probe 1 1)
  · by_cases h₂ : accepts (target a.val) (probe 1 3) = accepts (target b.val) (probe 1 3)
    · by_cases h₃ : accepts (target a.val) (probe 2 1) = accepts (target b.val) (probe 2 1)
      · by_cases h₄ : accepts (target a.val) (probe 2 3) = accepts (target b.val) (probe 2 3)
        · have hs : signature (target a.val) = signature (target b.val) := by
            simp only [signature, response, h₁, h₂, h₃, h₄]
          rw [(four_by_four_certificate a).2, (four_by_four_certificate b).2] at hs
          have ha : a.val ≤ 15 := Nat.le_of_lt_succ a.isLt
          have hb : b.val ≤ 15 := Nat.le_of_lt_succ b.isLt
          have hsub := congrArg (15 - ·) hs
          change 15 - (15 - a.val) = 15 - (15 - b.val) at hsub
          rw [Nat.sub_sub_self ha, Nat.sub_sub_self hb] at hsub
          exact False.elim (hne (Fin.eq_of_val_eq hsub))
        · exact ⟨probe 2 3, h₄⟩
      · exact ⟨probe 2 1, h₃⟩
    · exact ⟨probe 1 3, h₂⟩
  · exact ⟨probe 1 1, h₁⟩

end FourByFour

#print axioms step_subset_iff
#print axioms one_step_iff_largest_source
#print axioms one_step_iff_every_cell_covered
#print axioms uncovered_iff_cell_lost
#print axioms no_predecessor_iff_uncovered_cell
#print axioms omitted_row_obstruction
#print axioms omitted_column_obstruction
#print axioms row_partner_is_target_only_if_fixed
#print axioms column_partner_is_target_only_if_fixed
#print axioms row_partner_used_at_most_once
#print axioms column_partner_used_at_most_once
#print axioms pure_row_step
#print axioms pure_column_step
#print axioms y_acceptance_test
#print axioms y_deletes_one
#print axioms FourByFour.full_reached
#print axioms FourByFour.four_by_four_certificate
#print axioms FourByFour.four_by_four_targets_distinct
#print axioms FourByFour.four_by_four_separated

end ShuffleCore
