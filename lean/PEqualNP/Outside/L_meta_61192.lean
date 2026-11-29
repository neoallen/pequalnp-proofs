import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61192

abbrev State {c : ℕ} (d : Fin c → ℕ) := (j : Fin c) → Fin (d j)

def PrivateMin {n c : ℕ} {d : Fin c → ℕ}
    (code : Fin n → State d) (u : Fin n) (j : Fin c) : Prop :=
  ∀ a, a ≠ u → code u j < code a j

def PrivateMax {n c : ℕ} {d : Fin c → ℕ}
    (code : Fin n → State d) (u : Fin n) (j : Fin c) : Prop :=
  ∀ a, a ≠ u → code a j < code u j

def PrivateAt {n c : ℕ} {d : Fin c → ℕ}
    (code : Fin n → State d) (u : Fin n) (j : Fin c) : Prop :=
  PrivateMin code u j ∨ PrivateMax code u j

def cap {c : ℕ} (d : Fin c → ℕ) (j : Fin c) : ℕ :=
  if d j = 1 then 0 else if d j = 2 then 1 else 2

def middle {α : Type*} [LinearOrder α] (a b e : α) : α :=
  max (min a b) (min (max a b) e)

def Median {c : ℕ} {d : Fin c → ℕ} (a b e : State d) : State d :=
  fun j => middle (a j) (b j) (e j)

def Vote (a b e : Bool) : Bool := (a && b) || (a && e) || (b && e)

def Matches {c : ℕ} {d : Fin c → ℕ} (t target : State d)
    (visible : Finset (Fin c)) : Prop :=
  ∀ j ∈ visible, t j = target j

def Serves {n c k : ℕ} {d : Fin c → ℕ} (view : Fin k → Finset (Fin c))
    (r : Fin k → ℕ) (code : Fin n → State d) : Prop :=
  ∀ g : Fin n → Fin k → Bool, ∃ R : Fin k → State d → Bool → Prop,
    (∀ i a b e x y z, R i a x → R i b y → R i e z → R i (Median a b e) (Vote x y z)) ∧
    ∀ i u (E : Finset (Fin c)), E.card ≤ r i → ∀ v : Bool,
      (∃ t, R i t v ∧ ∀ j ∈ view i, j ∉ E → t j = code u j) ↔ v = g u i

noncomputable def privatePins {n c : ℕ} {d : Fin c → ℕ} (code : Fin n → State d)
    (u : Fin n) (visible : Finset (Fin c)) : Finset (Fin c) :=
  @Finset.filter _ (PrivateAt code u) (fun _ => Classical.propDecidable _) visible

end PEqualNP.Outside.L_meta_61192

namespace PEqualNP.Outside.L_meta_61192

section Order

variable {α : Type*} [LinearOrder α]

def Between (a t b : α) : Prop := (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a)

def AtLeastTwo (A B E : Prop) : Prop := (A ∧ B) ∨ (A ∧ E) ∨ (B ∧ E)

theorem atLeastTwo_imp {A B E A' B' E' : Prop} (a : A → A') (b : B → B')
    (e : E → E') (h : AtLeastTwo A B E) : AtLeastTwo A' B' E' := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,he⟩ | ⟨hb,he⟩
  · exact Or.inl ⟨a ha,b hb⟩
  · exact Or.inr (Or.inl ⟨a ha,e he⟩)
  · exact Or.inr (Or.inr ⟨b hb,e he⟩)

theorem middle_le_iff {a b e t : α} : middle a b e ≤ t ↔ AtLeastTwo (a ≤ t) (b ≤ t) (e ≤ t) := by
  simp only [middle, max_le_iff, min_le_iff, AtLeastTwo]
  tauto

theorem le_middle_iff {a b e t : α} : t ≤ middle a b e ↔ AtLeastTwo (t ≤ a) (t ≤ b) (t ≤ e) := by
  simp only [middle, le_max_iff, le_min_iff, AtLeastTwo]
  tauto

theorem middle_from_two {a b e t : α} (h : AtLeastTwo (a = t) (b = t) (e = t)) :
    middle a b e = t :=
  le_antisymm (middle_le_iff.mpr (atLeastTwo_imp le_of_eq le_of_eq le_of_eq h))
    (le_middle_iff.mpr (atLeastTwo_imp (fun q => le_of_eq q.symm)
      (fun q => le_of_eq q.symm) (fun q => le_of_eq q.symm) h))

theorem middle_of_between {a b t : α} (h : Between a t b) : middle a b t = t := by
  have ltmin : min a b ≤ t := h.elim (fun p => (min_le_left a b).trans p.1)
    (fun p => (min_le_right a b).trans p.1)
  have ltmax : t ≤ max a b := h.elim (fun p => p.2.trans (le_max_right a b))
    (fun p => p.2.trans (le_max_left a b))
  simp only [middle,min_eq_right ltmax,max_eq_right ltmin]

end Order

theorem vote_from_two {a b e t : Bool} (h : AtLeastTwo (a = t) (b = t) (e = t)) :
    Vote a b e = t := by
  cases t <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Vote]

theorem mem_privatePins {n c : ℕ} {d : Fin c → ℕ} {code : Fin n → State d}
    {u : Fin n} {visible : Finset (Fin c)} {j : Fin c} :
    j ∈ privatePins code u visible ↔ j ∈ visible ∧ PrivateAt code u j := by
  classical
  exact Finset.mem_filter

theorem bracket_pair {α β : Type*} [LinearOrder α] [LinearOrder β]
    {X : Type*} (P : X → Prop) (A : X → α) (B : X → β) (x : α) (y : β)
    (loA : ∃ a, P a ∧ A a ≤ x) (hiA : ∃ a, P a ∧ x ≤ A a)
    (loB : ∃ a, P a ∧ B a ≤ y) (hiB : ∃ a, P a ∧ y ≤ B a) :
    ∃ a b, P a ∧ P b ∧ Between (A a) x (A b) ∧ Between (B a) y (B b) := by
  obtain ⟨a,ha,hax⟩ := loA
  obtain ⟨b,hb,hbx⟩ := hiA
  by_cases hay : B a ≤ y
  · by_cases hby : y ≤ B b
    · exact ⟨a,b,ha,hb,Or.inl ⟨hax,hbx⟩,Or.inl ⟨hay,hby⟩⟩
    · obtain ⟨e,he,hey⟩ := hiB
      by_cases hex : x ≤ A e
      · exact ⟨a,e,ha,he,Or.inl ⟨hax,hex⟩,Or.inl ⟨hay,hey⟩⟩
      · exact ⟨b,e,hb,he,Or.inr ⟨(lt_of_not_ge hex).le,hbx⟩,
          Or.inl ⟨(lt_of_not_ge hby).le,hey⟩⟩
  · by_cases hby : B b ≤ y
    · exact ⟨a,b,ha,hb,Or.inl ⟨hax,hbx⟩,Or.inr ⟨hby,(lt_of_not_ge hay).le⟩⟩
    · obtain ⟨e,he,hey⟩ := loB
      by_cases hex : x ≤ A e
      · exact ⟨a,e,ha,he,Or.inl ⟨hax,hex⟩,Or.inr ⟨hey,(lt_of_not_ge hay).le⟩⟩
      · exact ⟨b,e,hb,he,Or.inr ⟨(lt_of_not_ge hex).le,hbx⟩,
          Or.inr ⟨hey,(lt_of_not_ge hby).le⟩⟩

theorem glue_pairs {c : ℕ} {d : Fin c → ℕ} (P : State d → Prop) (target : State d)
    (closed : ∀ a b e, P a → P b → P e → P (Median a b e)) (existsAny : ∃ a, P a)
    (support : Finset (Fin c))
    (pairs : ∀ j ∈ support, ∀ l ∈ support, ∃ a, P a ∧ a j = target j ∧ a l = target l) :
    ∃ a, P a ∧ Matches a target support := by
  induction support using Finset.strongInductionOn with
  | _ support ih =>
    by_cases hn : support.Nonempty
    · obtain ⟨a,ha⟩ := hn
      by_cases single : ∀ j ∈ support, j = a
      · obtain ⟨t,ht,hit,_⟩ := pairs a ha a ha
        exact ⟨t,ht,fun j hj => by rw [single j hj]; exact hit⟩
      · push Not at single
        obtain ⟨b,hb,hba⟩ := single
        by_cases two : ∀ j ∈ support, j = a ∨ j = b
        · obtain ⟨t,ht,hita,hitb⟩ := pairs a ha b hb
          refine ⟨t,ht,?_⟩
          intro j hj
          rcases two j hj with rfl | rfl
          · exact hita
          · exact hitb
        · push Not at two
          obtain ⟨e,he,hea,heb⟩ := two
          have erasePairs (z : Fin c) (j : Fin c) (hj : j ∈ support.erase z)
              (l : Fin c) (hl : l ∈ support.erase z) :=
            pairs j (Finset.mem_of_mem_erase hj) l (Finset.mem_of_mem_erase hl)
          obtain ⟨ta,pa,xa⟩ := ih _ (Finset.erase_ssubset ha) (erasePairs a)
          obtain ⟨tb,pb,xb⟩ := ih _ (Finset.erase_ssubset hb) (erasePairs b)
          obtain ⟨te,pe,xe⟩ := ih _ (Finset.erase_ssubset he) (erasePairs e)
          refine ⟨Median ta tb te,closed ta tb te pa pb pe,?_⟩
          intro j hj
          change middle (ta j) (tb j) (te j) = target j
          apply middle_from_two
          by_cases ja : j = a
          · subst j
            exact Or.inr (Or.inr ⟨xb a (Finset.mem_erase.mpr ⟨hba.symm,hj⟩),
              xe a (Finset.mem_erase.mpr ⟨hea.symm,hj⟩)⟩)
          · by_cases jb : j = b
            · subst j
              exact Or.inr (Or.inl ⟨xa b (Finset.mem_erase.mpr ⟨ja,hj⟩),
                xe b (Finset.mem_erase.mpr ⟨heb.symm,hj⟩)⟩)
            · exact Or.inl ⟨xa j (Finset.mem_erase.mpr ⟨ja,hj⟩),
                xb j (Finset.mem_erase.mpr ⟨jb,hj⟩)⟩
    · obtain ⟨t,ht⟩ := existsAny
      exact ⟨t,ht,fun j hj => (hn ⟨j,hj⟩).elim⟩

end PEqualNP.Outside.L_meta_61192

namespace PEqualNP.Outside.L_meta_61192

theorem another_name {n : ℕ} (hn : 2 ≤ n) (u : Fin n) : ∃ a, a ≠ u := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  by_cases eq : a = u
  · refine ⟨b,?_⟩
    intro hb
    have impossible : (1 : ℕ) = 0 := congrArg Fin.val (hb.trans eq.symm)
    omega
  · exact ⟨a,eq⟩

theorem nonprivate_bounds {n c : ℕ} {d : Fin c → ℕ} {code : Fin n → State d}
    {u : Fin n} {j : Fin c} (h : ¬PrivateAt code u j) :
    (∃ a, a ≠ u ∧ code a j ≤ code u j) ∧ (∃ a, a ≠ u ∧ code u j ≤ code a j) := by
  constructor
  · by_contra absent
    exact h (Or.inl (fun a ne => lt_of_not_ge (fun le => absent ⟨a,ne,le⟩)))
  · by_contra absent
    exact h (Or.inr (fun a ne => lt_of_not_ge (fun le => absent ⟨a,ne,le⟩)))

theorem private_of_serves {n c k : ℕ} {d : Fin c → ℕ} (hn : 3 ≤ n)
    {view : Fin k → Finset (Fin c)} {r : Fin k → ℕ} {code : Fin n → State d}
    (h : Serves view r code) : ∀ i u, r i < (privatePins code u (view i)).card := by
  classical
  intro i u
  by_contra tooFew
  let E := privatePins code u (view i)
  have allowed : E.card ≤ r i := Nat.le_of_not_gt tooFew
  let g : Fin n → Fin k → Bool := fun a _ => decide (a = u)
  have bitOn : g u i = true := by simp [g]
  have bitOff {a : Fin n} (ne : a ≠ u) : g a i = false := by simp [g, ne]
  obtain ⟨R, closed, answer⟩ := h g
  have sample (a : Fin n) : ∃ t, R i t (g a i) ∧ Matches t (code a) (view i) := by
    obtain ⟨t,ht,agreesAt⟩ := (answer i a ∅ (by simp) (g a i)).2 rfl
    exact ⟨t,ht,fun j hj => agreesAt j hj (by simp)⟩
  choose s present agrees using sample
  have marked : R i (s u) true := by simpa only [bitOn] using present u
  have unmarked (a : Fin n) (ne : a ≠ u) : R i (s a) false :=
    by simpa only [bitOff ne] using present a
  obtain ⟨other, hother⟩ := another_name (by omega) u
  have noPrivate (j : Fin c) (hj : j ∈ view i \ E) : ¬PrivateAt code u j := by
    have hmem := Finset.mem_sdiff.mp hj
    exact fun isExtreme => hmem.2 (mem_privatePins.mpr ⟨hmem.1,isExtreme⟩)
  have ⟨t, off, all⟩ := glue_pairs (fun t => R i t false) (code u)
    (fun a b e ra rb re => closed i a b e false false false ra rb re)
    ⟨s other,unmarked other hother⟩ (view i \ E) (by
      intro j hj l hl
      obtain ⟨loJ,hiJ⟩ := nonprivate_bounds (noPrivate j hj)
      obtain ⟨loL,hiL⟩ := nonprivate_bounds (noPrivate l hl)
      obtain ⟨a,b,ha,hb,hitJ,hitL⟩ := bracket_pair (fun a => a ≠ u)
        (fun a => code a j) (fun a => code a l) (code u j) (code u l) loJ hiJ loL hiL
      have hit (q : Fin c) (hq : q ∈ view i)
          (between : Between (code a q) (code u q) (code b q)) :
          Median (s a) (s b) (s u) q = code u q := by
        change middle (s a q) (s b q) (s u q) = code u q
        rw [agrees a q hq, agrees b q hq, agrees u q hq]
        exact middle_of_between between
      exact ⟨Median (s a) (s b) (s u),
        closed i (s a) (s b) (s u) false false true (unmarked a ha) (unmarked b hb) marked,
        hit j (Finset.mem_sdiff.mp hj).1 hitJ, hit l (Finset.mem_sdiff.mp hl).1 hitL⟩)
  have bad := (answer i u E allowed false).1
    ⟨t,off,fun j hj he => all j (Finset.mem_sdiff.mpr ⟨hj,he⟩)⟩
  simp only [bitOn, Bool.false_eq_true] at bad

end PEqualNP.Outside.L_meta_61192

namespace PEqualNP.Outside.L_meta_61192

def Guards {n c k : ℕ} {d : Fin c → ℕ} (code : Fin n → State d)
    (view : Fin k → Finset (Fin c)) (g : Fin n → Fin k → Bool)
    (i : Fin k) (t : State d) (v : Bool) : Prop :=
  ∀ j ∈ view i, ∀ u,
    (PrivateMin code u j → t j ≤ code u j → v = g u i) ∧
    (PrivateMax code u j → code u j ≤ t j → v = g u i)

theorem guards_closed {n c k : ℕ} {d : Fin c → ℕ} {code : Fin n → State d}
    {view : Fin k → Finset (Fin c)} {g : Fin n → Fin k → Bool} {i : Fin k}
    {a b e : State d} {x y z : Bool} (ha : Guards code view g i a x)
    (hb : Guards code view g i b y) (he : Guards code view g i e z) :
    Guards code view g i (Median a b e) (Vote x y z) := by
  intro j hj u
  constructor
  · intro least below
    exact vote_from_two (atLeastTwo_imp ((ha j hj u).1 least) ((hb j hj u).1 least)
      ((he j hj u).1 least) (middle_le_iff.mp below))
  · intro most above
    exact vote_from_two (atLeastTwo_imp ((ha j hj u).2 most) ((hb j hj u).2 most)
      ((he j hj u).2 most) (le_middle_iff.mp above))

theorem code_guarded {n c k : ℕ} {d : Fin c → ℕ} (code : Fin n → State d)
    (view : Fin k → Finset (Fin c)) (g : Fin n → Fin k → Bool) (i : Fin k) (u : Fin n) :
    Guards code view g i (code u) (g u i) := by
  intro j _ v
  by_cases same : u = v
  · subst v
    constructor <;> intros <;> rfl
  · exact ⟨fun least below => (not_le_of_gt (least u same) below).elim,
      fun most above => (not_le_of_gt (most u same) above).elim⟩

theorem serves_of_private {n c k : ℕ} {d : Fin c → ℕ}
    {view : Fin k → Finset (Fin c)} {r : Fin k → ℕ} {code : Fin n → State d}
    (h : ∀ i u, r i < (privatePins code u (view i)).card) : Serves view r code := by
  intro g
  refine ⟨Guards code view g, (fun _ _ _ _ _ _ _ => guards_closed), ?_⟩
  intro i u E hE v
  constructor
  · rintro ⟨t,ht,agreesAt⟩
    have notErased : ¬ privatePins code u (view i) ⊆ E := fun sub =>
      (not_le_of_gt (h i u)) ((Finset.card_le_card sub).trans hE)
    obtain ⟨j,hj,hje⟩ := Finset.not_subset.mp notErased
    obtain ⟨visible, extreme⟩ := mem_privatePins.mp hj
    have eq := agreesAt j visible hje
    rcases extreme with least | most
    · exact (ht j visible u).1 least eq.le
    · exact (ht j visible u).2 most eq.ge
  · intro eq
    subst v
    exact ⟨code u, code_guarded code view g i u, fun _ _ _ => rfl⟩

end PEqualNP.Outside.L_meta_61192

namespace PEqualNP.Outside.L_meta_61192

open Finset

private def pinLow {n width : ℕ} (label : Fin n → Fin width) (u : Fin n) : Prop :=
  ∀ v, v ≠ u → label u < label v

private def pinHigh {n width : ℕ} (label : Fin n → Fin width) (u : Fin n) : Prop :=
  ∀ v, v ≠ u → label v < label u

private noncomputable def privateNames {n width : ℕ} (label : Fin n → Fin width) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun u => pinLow label u ∨ pinHigh label u

private theorem mem_privateNames {n width : ℕ} (label : Fin n → Fin width) (u : Fin n) :
    u ∈ privateNames label ↔ pinLow label u ∨ pinHigh label u := by
  simp only [privateNames, mem_filter, mem_univ, true_and]

private theorem third_name {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
  classical
  by_contra no
  have sub : (univ : Finset (Fin n)) ⊆ {u, v} := by
    intro w _
    by_cases hu : w = u
    · exact mem_insert.mpr (Or.inl hu)
    by_cases hv : w = v
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hv))
    exact False.elim (no ⟨w, hu, hv⟩)
  have sz := (card_le_card sub).trans card_le_two
  simp only [card_univ, Fintype.card_fin] at sz
  omega

private theorem low_unique {n width : ℕ} {label : Fin n → Fin width} {a b : Fin n}
    (ha : pinLow label a) (hb : pinLow label b) : a = b := by
  by_contra h
  exact (lt_asymm (ha b (Ne.symm h))) (hb a h)

private theorem high_unique {n width : ℕ} {label : Fin n → Fin width} {a b : Fin n}
    (ha : pinHigh label a) (hb : pinHigh label b) : a = b := by
  by_contra h
  exact (lt_asymm (ha b (Ne.symm h))) (hb a h)

private theorem one_width_no_private {n : ℕ} (hn : 3 ≤ n) (label : Fin n → Fin 1) :
    privateNames label = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨v, hv, _⟩ := third_name hn u u
  have eq : label v = label u := Subsingleton.elim _ _
  rcases (mem_privateNames label u).mp hu with low | high
  · exact (lt_irrefl _) (eq ▸ low v hv)
  · exact (lt_irrefl _) (eq ▸ high v hv)

private theorem two_width_no_both {n : ℕ} (hn : 3 ≤ n) {label : Fin n → Fin 2} {a b : Fin n}
    (ha : pinLow label a) (hb : pinHigh label b) : False := by
  obtain ⟨w, hwa, hwb⟩ := third_name hn a b
  have p : (label a).val < (label w).val := ha w hwa
  have q : (label w).val < (label b).val := hb w hwb
  have sz := (label b).isLt
  omega

private theorem pin_capacity {n width : ℕ} (hn : 3 ≤ n) (label : Fin n → Fin width) :
    (privateNames label).card ≤ (if width = 1 then 0 else if width = 2 then 1 else 2) := by
  classical
  split_ifs with h1 h2
  · subst width
    simp [one_width_no_private hn label]
  · subst width
    apply card_le_one.mpr
    intro a ha b hb
    rcases (mem_privateNames label a).mp ha with amin | amax <;>
      rcases (mem_privateNames label b).mp hb with bmin | bmax
    · exact low_unique amin bmin
    · exact False.elim (two_width_no_both hn amin bmax)
    · exact False.elim (two_width_no_both hn bmin amax)
    · exact high_unique amax bmax
  · let mins := (univ : Finset (Fin n)).filter (pinLow label)
    let maxs := (univ : Finset (Fin n)).filter (pinHigh label)
    have hm : mins.card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
      low_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hx : maxs.card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
      high_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have sub : privateNames label ⊆ mins ∪ maxs := by
      intro u hu
      rcases (mem_privateNames label u).mp hu with lo | hi
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, lo⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

private theorem assign_pin {n width : ℕ} (hwidth : 0 < width) (T : Finset (Fin n))
    (small : T.card ≤ (if width = 1 then 0 else if width = 2 then 1 else 2)) :
    ∃ label : Fin n → Fin width, ∀ u ∈ T, pinLow label u ∨ pinHigh label u := by
  classical
  have cap_two : (if width = 1 then 0 else if width = 2 then 1 else 2) ≤ 2 := by
    split_ifs <;> decide
  have casesT : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by
    have := small.trans cap_two
    omega
  rcases casesT with h0 | h1 | h2
  · rw [card_eq_zero.mp h0]
    exact ⟨fun _ => ⟨0, hwidth⟩, fun _ h => (notMem_empty _ h).elim⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have w2 : 1 < width := by
      by_contra hn
      have eq : width = 1 := by omega
      simp [eq] at small
    let label (u : Fin n) : Fin width := if u = a then ⟨0,hwidth⟩ else ⟨1,w2⟩
    refine ⟨label, ?_⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    left
    intro v hv
    simp [label, hv, Fin.lt_def]
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have w2 : 1 < width := by
      by_contra hn
      have eq : width = 1 := by omega
      simp [eq, hab] at small
    have w3 : 2 < width := by
      by_contra hn
      have eq : width = 2 := by omega
      simp [eq, hab] at small
    let label (u : Fin n) : Fin width :=
      if u = a then ⟨0,hwidth⟩ else if u = b then ⟨2,w3⟩ else ⟨1,w2⟩
    refine ⟨label, ?_⟩
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · left
      intro v hv
      by_cases h : v = b <;> simp [label, hab.symm, hv, h, Fin.lt_def]
    · right
      intro v hv
      by_cases h : v = a <;> simp [label, hab.symm, hv, h, Fin.lt_def]

noncomputable def placedPins {n c : ℕ} (T : Fin c → Finset (Fin n)) (u : Fin n)
    (visible : Finset (Fin c)) : Finset (Fin c) :=
  @Finset.filter _ (fun j => u ∈ T j) (fun _ => Classical.propDecidable _) visible

private theorem mem_placedPins {n c : ℕ} {T : Fin c → Finset (Fin n)} {u : Fin n}
    {visible : Finset (Fin c)} {j : Fin c} :
    j ∈ placedPins T u visible ↔ j ∈ visible ∧ u ∈ T j := by
  simp only [placedPins, mem_filter]

private theorem mem_capacityPrivate {n c : ℕ} {d : Fin c → ℕ} {code : Fin n → State d}
    {u : Fin n} {visible : Finset (Fin c)} {j : Fin c} :
    j ∈ privatePins code u visible ↔ j ∈ visible ∧ PrivateAt code u j := by
  simp only [privatePins, mem_filter]

theorem placement_iff {n c k : ℕ} (hn : 3 ≤ n) (d : Fin c → ℕ) (hd : ∀ j, 0 < d j)
    (view : Fin k → Finset (Fin c)) (r : Fin k → ℕ) :
    (∃ code : Fin n → State d,
      ∀ i u, r i < (privatePins code u (view i)).card) ↔
    ∃ T : Fin c → Finset (Fin n), (∀ j, (T j).card ≤ cap d j) ∧
      ∀ i u, r i < (placedPins T u (view i)).card := by
  classical
  constructor
  · rintro ⟨code, enough⟩
    let T (j : Fin c) := privateNames (fun u => code u j)
    refine ⟨T, fun j => pin_capacity hn _, ?_⟩
    intro i u
    have eq : placedPins T u (view i) = privatePins code u (view i) := by
      ext j
      simp only [mem_placedPins, mem_capacityPrivate, T, mem_privateNames,
        PrivateAt, PrivateMin, PrivateMax, pinLow, pinHigh]
    simpa only [eq] using enough i u
  · rintro ⟨T, bound, enough⟩
    have hlabel (j : Fin c) := assign_pin (hd j) (T j) (bound j)
    choose label hlabel using hlabel
    let code (u : Fin n) (j : Fin c) := label j u
    refine ⟨code, fun i u => (enough i u).trans_le ?_⟩
    apply card_le_card
    intro j hj
    obtain ⟨hv, ht⟩ := mem_placedPins.mp hj
    exact mem_capacityPrivate.mpr ⟨hv, hlabel j u ht⟩

end PEqualNP.Outside.L_meta_61192

namespace PEqualNP.Outside.L_meta_61192

private theorem capacity_decider (w : ℕ) :
    (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
     if w = 1 then 0 else if w = 2 then 1 else 2) =
    (if w = 1 then 0 else if w = 2 then 1 else 2) := by
  by_cases one : w = 1 <;> by_cases two : w = 2 <;> simp [one, two]

end PEqualNP.Outside.L_meta_61192

open PEqualNP.Outside.L_meta_61192 in
theorem PEqualNP.Outside.L_meta_61192 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ n c k : Nat, 3 ≤ n → let N := Fin n
  let C := Fin c
  let I := Fin k
  ∀ (d : C → Nat) (view : I → Finset C) (r : I → Nat), (∀ j, 0 < d j) →
    let S := (j : C) → Fin (d j)
    let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
    let wm := fun (a b e : Bool) => (a && b) || (a && e) || (b && e)
    let serves := fun (code : N → S) => ∀ g : N → I → Bool,
      ∃ R : I → S → Bool → Prop,
        (∀ i a b e x y z, R i a x → R i b y → R i e z → R i (sm a b e) (wm x y z)) ∧
        ∀ i u (E : Finset C), E.card ≤ r i → ∀ v : Bool,
          (∃ t, R i t v ∧ ∀ j ∈ view i, j ∉ E → t j = code u j) ↔ v = g u i
    let privateAt := fun (code : N → S) (u : N) (j : C) =>
      (∀ a, a ≠ u → code u j < code a j) ∨ (∀ a, a ≠ u → code a j < code u j)
    let cap := fun j : C => if d j = 1 then 0 else if d j = 2 then 1 else 2
    (∀ code, serves code ↔ ∀ i u, r i < ((view i).filter (privateAt code u)).card) ∧
    ((∃ code, serves code) ↔ ∃ T : C → Finset N,
      (∀ j, (T j).card ≤ cap j) ∧ ∀ i u, r i < ((view i).filter (fun j => u ∈ T j)).card)) := by
  dsimp only
  intro n c k hn d view r hd
  have filterDecider (p : Fin c → Prop) (h : DecidablePred p) (s : Finset (Fin c)) :
      @Finset.filter _ p h s = @Finset.filter _ p (fun j => Classical.propDecidable (p j)) s := by
    ext j
    simp only [Finset.mem_filter]
  simp only [filterDecider, capacity_decider]
  change (∀ code : Fin n → State d, Serves view r code ↔
      ∀ i u, r i < (privatePins code u (view i)).card) ∧
    ((∃ code : Fin n → State d, Serves view r code) ↔
      ∃ T : Fin c → Finset (Fin n), (∀ j, (T j).card ≤ cap d j) ∧
        ∀ i u, r i < (placedPins T u (view i)).card)
  have fixed (code : Fin n → State d) : Serves view r code ↔
      ∀ i u, r i < (privatePins code u (view i)).card :=
    ⟨private_of_serves hn, serves_of_private⟩
  exact ⟨fixed, (exists_congr fixed).trans (placement_iff hn d hd view r)⟩
