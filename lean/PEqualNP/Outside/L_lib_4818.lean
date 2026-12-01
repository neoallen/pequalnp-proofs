import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4818

open scoped BigOperators

def bit (m : Nat) (v : Bool) : ZMod m := if v then 1 else 0

def InHull (m : Nat) {n : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod m,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit m (p i)) = bit m (x i)

noncomputable def hull (m : Nat) {n : Nat} (R : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHull m R x)
    (fun x => Classical.propDecidable (InHull m R x)) Finset.univ

theorem hull_ne_of_witness (m : Nat) {n : Nat} (R : Finset (Fin n → Bool))
    (x : Fin n → Bool) (outside : x ∉ R) (hit : InHull m R x) : hull m R ≠ R := by
  classical
  intro equal
  apply outside
  rw [← equal]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hit⟩


def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 12, 17, 36, 38, 44, 52, 60, 67, 75, 83, 89, 91, 110, 115, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem result : hull 2 rel ≠ rel := by
  apply hull_ne_of_witness _ _ ![true, false, true, false, false, false, false]
  · decide +kernel
  · refine ⟨fun p => if p = ![false, false, false, false, false, false, false] then 1 else if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, false, true, false, false, false, false] then 1 else 0, ?_, ?_⟩
    · decide +kernel
    · decide +kernel

end PEqualNP.Outside.L_lib_4818

theorem PEqualNP.Outside.L_lib_4818 :
  (
    ¬ (
      let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
      let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
        ∃ c : (Fin 7 → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
      let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
        @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
          Finset.univ
      let rel : Finset (Fin 7 → Bool) :=
        Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 12, 17, 36, 38, 44, 52, 60, 67, 75, 83, 89, 91, 110, 115, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
      rel = hull 2 rel
    )
  ) := by
  exact fun equal => PEqualNP.Outside.L_lib_4818.result equal.symm
