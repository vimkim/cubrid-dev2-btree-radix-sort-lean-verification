import Std

/-! An executable specification of §§3, 5, 6 and 8 of radix.html.
    Digits are already encoded in their requested direction. The tie comparator
    handles the unencoded suffix, then the instance OID in ascending order.
    Lists model slot/word pairs; they do not model an in-place allocation. -/
namespace Radix

abbrev Digit (α : Type) := α → Fin 256

/-- Compare the first unequal encoded byte, then the suffix/OID comparator. -/
def leBy (ds : List (Digit α)) (tie : α → α → Bool) (a b : α) : Bool :=
  match ds with
  | [] => tie a b
  | d :: rest => if d a = d b then leBy rest tie a b else decide (d a < d b)

structure TotalPreorder (le : α → α → Bool) : Prop where
  trans : ∀ a b c, le a b → le b c → le a c
  total : ∀ a b, le a b || le b a

theorem leBy_order (ds : List (Digit α)) (tie : α → α → Bool)
    (h : TotalPreorder tie) : TotalPreorder (leBy ds tie) := by
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    constructor
    · intro a b c hab hbc
      simp only [leBy] at *
      split at hab <;> split at hbc <;> split
      all_goals first | assumption | exact ih.trans a b c hab hbc | (simp_all <;> omega)
    · intro a b
      by_cases hab : d a = d b
      · simpa only [leBy, if_pos hab, if_pos hab.symm] using ih.total a b
      · simp only [leBy, if_neg hab, if_neg (Ne.symm hab), Bool.or_eq_true, decide_eq_true_eq]
        change (d a).val < (d b).val ∨ (d b).val < (d a).val
        have : (d a).val ≠ (d b).val := fun heq => hab (Fin.ext heq)
        omega

/-- Stable insertion, as in §6.2; all comparisons use the same order. -/
def insert (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insert le a bs

def insertionSort (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => insert le a (insertionSort le as)

theorem insert_perm (le : α → α → Bool) (a : α) (xs : List α) :
    (insert le a xs).Perm (a :: xs) := by
  induction xs with
  | nil => simp [insert]
  | cons b bs ih =>
    simp only [insert]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)

theorem insertionSort_perm (le : α → α → Bool) (xs : List α) :
    (insertionSort le xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih => exact (insert_perm le a _).trans (ih.cons a)

theorem insert_sorted (le : α → α → Bool) (h : TotalPreorder le) (a : α) (xs : List α)
    (hs : xs.Pairwise (fun a b => le a b = true)) :
    (insert le a xs).Pairwise (fun a b => le a b = true) := by
  induction xs with
  | nil => simp [insert]
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hs
    simp only [insert]
    split <;> rename_i hab
    · apply List.pairwise_cons.mpr
      refine ⟨?_, hs⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hab
      · exact h.trans a b c hab (hb c hc)
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih hbs⟩
      intro c hc
      have hc' := (insert_perm le a bs).mem_iff.mp hc
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · have := h.total c b; simp_all
      · exact hb c hc'

theorem insertionSort_sorted (le : α → α → Bool) (h : TotalPreorder le) (xs : List α) :
    (insertionSort le xs).Pairwise (fun a b => le a b = true) := by
  induction xs with
  | nil => simp [insertionSort]
  | cons a as ih => exact insert_sorted le h a _ ih

/-- Increasing bucket order, with a stable left-to-right filter per bucket.
    `finish` recursively processes each bucket. The array implementation can
    replace filters with histogram/prefix-sum/scatter if it refines this model. -/
def collect (d : Digit α) (finish : List α → List α) : Nat → List α → List α
  | 0, _ => []
  | n + 1, xs => collect d finish n xs ++ finish (xs.filter (fun a => (d a).val == n))

theorem filter_split (d : Digit α) (n : Nat) (xs : List α) :
    ((xs.filter (fun a => decide ((d a).val < n))) ++
      xs.filter (fun a => (d a).val == n)).Perm
      (xs.filter (fun a => decide ((d a).val < n + 1))) := by
  have hp := List.filter_append_perm (fun a => decide ((d a).val < n))
    (xs.filter (fun a => decide ((d a).val < n + 1)))
  have h₁ : (xs.filter (fun a => decide ((d a).val < n + 1))).filter
      (fun a => decide ((d a).val < n)) = xs.filter (fun a => decide ((d a).val < n)) := by
    rw [List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h₂ : (xs.filter (fun a => decide ((d a).val < n + 1))).filter
      (fun a => !decide ((d a).val < n)) = xs.filter (fun a => (d a).val == n) := by
    rw [List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [h₁, h₂] at hp
  exact hp

theorem collect_perm (d : Digit α) (finish : List α → List α)
    (hf : ∀ xs, (finish xs).Perm xs) (n : Nat) (xs : List α) :
    (collect d finish n xs).Perm (xs.filter (fun a => decide ((d a).val < n))) := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    exact ((ih.append (hf _))).trans (filter_split d n xs)

theorem collect_sorted (d : Digit α) (rest : List (Digit α)) (tie : α → α → Bool)
    (finish : List α → List α) (hp : ∀ xs, (finish xs).Perm xs)
    (hs : ∀ xs, (finish xs).Pairwise (fun a b => leBy rest tie a b = true))
    (n : Nat) (xs : List α) :
    (collect d finish n xs).Pairwise (fun a b => leBy (d :: rest) tie a b = true) := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · apply (hs _).imp_of_mem
      intro a b ha hb hab
      have ha' := (List.mem_filter.mp ((hp _).mem_iff.mp ha)).2
      have hb' := (List.mem_filter.mp ((hp _).mem_iff.mp hb)).2
      simp only [beq_iff_eq] at ha' hb'
      have heq : d a = d b := Fin.ext (ha'.trans hb'.symm)
      simpa [leBy, heq] using hab
    · intro a ha b hb
      have ha' := (List.mem_filter.mp ((collect_perm d finish hp n xs).mem_iff.mp ha)).2
      have hb' := (List.mem_filter.mp ((hp _).mem_iff.mp hb)).2
      simp only [decide_eq_true_eq] at ha'
      simp only [beq_iff_eq] at hb'
      have hlt : d a < d b := by change (d a).val < (d b).val; omega
      have hne : d a ≠ d b := by intro heq; rw [heq] at hlt; exact (Nat.lt_irrefl _ hlt)
      simp [leBy, hne, hlt]

/-- MSD with the documented cutoff. Exhausted keys use the suffix/OID order.
    A composite key is a concatenation of column digits; an unsupported suffix
    stays in `tie`. Skipping equal bytes is extensionally the same recursion. -/
def msd (cutoff : Nat) (tie : α → α → Bool) : List (Digit α) → List α → List α
  | [], xs => insertionSort tie xs
  | d :: ds, xs =>
    if xs.length ≤ cutoff then insertionSort (leBy (d :: ds) tie) xs
    else collect d (msd cutoff tie ds) 256 xs

theorem msd_perm (cutoff : Nat) (tie : α → α → Bool)
    (ds : List (Digit α)) (xs : List α) : (msd cutoff tie ds xs).Perm xs := by
  induction ds generalizing xs with
  | nil => exact insertionSort_perm tie xs
  | cons d ds ih =>
    simp only [msd]
    split
    · exact insertionSort_perm _ xs
    · have h := collect_perm d (msd cutoff tie ds) ih 256 xs
      have heq : xs.filter (fun a => decide ((d a).val < 256)) = xs := by
        apply List.filter_eq_self.mpr
        intro a _; simp [(d a).isLt]
      rw [heq] at h
      exact h

theorem msd_sorted (cutoff : Nat) (tie : α → α → Bool) (h : TotalPreorder tie)
    (ds : List (Digit α)) (xs : List α) :
    (msd cutoff tie ds xs).Pairwise (fun a b => leBy ds tie a b = true) := by
  induction ds generalizing xs with
  | nil => exact insertionSort_sorted tie h xs
  | cons d ds ih =>
    simp only [msd]
    split
    · exact insertionSort_sorted _ (leBy_order _ _ h) xs
    · exact collect_sorted d ds tie _ (msd_perm cutoff tie ds) ih 256 xs

/-- The bridge to the real comparator is an explicit obligation, not an axiom. -/
theorem msd_correct_for_comparator (cutoff : Nat) (tie cmp : α → α → Bool)
    (h : TotalPreorder tie) (ds : List (Digit α))
    (encoding_correct : ∀ a b, leBy ds tie a b = cmp a b) (xs : List α) :
    (msd cutoff tie ds xs).Perm xs ∧
    (msd cutoff tie ds xs).Pairwise (fun a b => cmp a b = true) := by
  refine ⟨msd_perm _ _ _ _, ?_⟩
  simpa only [encoding_correct] using msd_sorted cutoff tie h ds xs

end Radix

namespace Radix
/-- Under an antisymmetric record comparator (e.g. unique key/OID identities),
    the radix result equals an independent comparison-sort result exactly. -/
theorem msd_eq_comparisonSort (cutoff : Nat) (tie : α → α → Bool)
    (h : TotalPreorder tie) (ds : List (Digit α)) (xs : List α)
    (antisymm : ∀ a b, a ∈ xs → b ∈ xs → leBy ds tie a b → leBy ds tie b a → a = b) :
    msd cutoff tie ds xs = xs.mergeSort (leBy ds tie) := by
  have ho := leBy_order ds tie h
  apply List.Perm.eq_of_sorted (le := fun a b => leBy ds tie a b = true)
  · intro a b ha hb hab hba
    exact antisymm a b ((msd_perm cutoff tie ds xs).mem_iff.mp ha)
      ((List.mergeSort_perm xs _).mem_iff.mp hb) hab hba
  · exact msd_sorted cutoff tie h ds xs
  · exact List.sorted_mergeSort ho.trans ho.total xs
  · exact (msd_perm cutoff tie ds xs).trans (List.mergeSort_perm xs _).symm

/-- Input permutation affects neither the result nor its OID tie order when
    the comparator distinguishes record identities. -/
theorem msd_arrival_independent (cutoff : Nat) (tie : α → α → Bool)
    (h : TotalPreorder tie) (ds : List (Digit α))
    (xs ys : List α) (hp : xs.Perm ys)
    (antisymm : ∀ a b, a ∈ xs → b ∈ xs → leBy ds tie a b → leBy ds tie b a → a = b) :
    msd cutoff tie ds xs = msd cutoff tie ds ys := by
  apply List.Perm.eq_of_sorted (le := fun a b => leBy ds tie a b = true)
  · intro a b ha hb hab hba
    exact antisymm a b ((msd_perm cutoff tie ds xs).mem_iff.mp ha)
      (hp.mem_iff.mpr ((msd_perm cutoff tie ds ys).mem_iff.mp hb)) hab hba
  · exact msd_sorted cutoff tie h ds xs
  · exact msd_sorted cutoff tie h ds ys
  · exact (msd_perm cutoff tie ds xs).trans (hp.trans (msd_perm cutoff tie ds ys).symm)

/-- A safe form of §5.1's shortcut checks the complete order, including OIDs. -/
def monotoneFastPath (le : α → α → Bool) (xs : List α) : Option (List α) :=
  if xs.Pairwise (fun a b => le a b = true) then some xs
  else if xs.reverse.Pairwise (fun a b => le a b = true) then some xs.reverse
  else none

theorem monotoneFastPath_correct (le : α → α → Bool) (xs ys : List α)
    (h : monotoneFastPath le xs = some ys) :
    ys.Perm xs ∧ ys.Pairwise (fun a b => le a b = true) := by
  unfold monotoneFastPath at h
  split at h
  · cases h; exact ⟨.refl _, by assumption⟩
  · split at h
    · cases h; exact ⟨List.reverse_perm _, by assumption⟩
    · contradiction
end Radix

namespace Radix
/-- Word/column grouping does not change the logical digit order. -/
theorem leBy_append (first rest : List (Digit α)) (tie : α → α → Bool) (a b : α) :
    leBy (first ++ rest) tie a b = leBy first (leBy rest tie) a b := by
  induction first with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, leBy, ih]

/-- A known-constant byte can be skipped without changing comparison. -/
theorem skip_constant_byte (d : Digit α) (ds : List (Digit α))
    (tie : α → α → Bool) (a b : α) (same : d a = d b) :
    leBy (d :: ds) tie a b = leBy ds tie a b := by simp [leBy, same]

/-- At key exhaustion, OID/suffix comparison is the remaining order. -/
theorem equal_digits_use_tie (ds : List (Digit α)) (tie : α → α → Bool) (a b : α)
    (same : ∀ d ∈ ds, d a = d b) : leBy ds tie a b = tie a b := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := same d (by simp)
    have ht := ih (fun e he => same e (by simp [he]))
    simp only [leBy, if_pos hd, ht]
end Radix
