import RandomGrid.Marked
import Mathlib.Data.Fintype.Card

/-! A trace with r red sites is described by the r positions they
occupy. There are at most k^r possibilities for a fixed red core. -/
namespace RandomGrid.Tagged
open Finset Real PrefixLaw
noncomputable section
variable {V : Type*} [DecidableEq V]

def trace (a : List (V × Bool)) := a.map (symbol isRed)

def traces (F : Finset (Finset V)) (C : Finset V) :=
  (covers F C).biUnion (fun X => (orders (marked C X)).image trace)

def index {α : Type*} [DecidableEq α] (a : List α) (x : α) := a.idxOf x

omit [DecidableEq V] in
theorem index_lt {α : Type*} [DecidableEq α] {a : List α} {x : α} (hx : x ∈ a) :
    index a x < a.length := List.idxOf_lt_length hx

omit [DecidableEq V] in
theorem index_val {α : Type*} [DecidableEq α] {a : List α} {x : α} (hx : x ∈ a) :
    a[index a x]'(index_lt hx) = x := List.getElem_idxOf (index_lt hx)

omit [DecidableEq V] in
theorem red_symbol {a : List (V × Bool)} {i : ℕ} (hi : i < a.length) {x : V} :
    symbol isRed a[i] = some (x,true) ↔ a[i] = (x,true) := by
  by_cases h : isRed a[i]
  · simp [symbol,h]
  · simp only [symbol, if_neg h, reduceCtorEq, false_iff]
    intro he
    apply h
    rw [he]; rfl

theorem red_position {a : List (V × Bool)} (hn : a.Nodup)
    {i : ℕ} (hi : i < (trace a).length) {x : V}
    (he : (trace a)[i] = some (x,true)) :
    index (trace a) (some (x,true)) = i := by
  have hs : i < a.length := by simpa [trace] using hi
  have hh : a[i] = (x,true) := (red_symbol hs).mp (by simpa only [trace,List.getElem_map] using he)
  have hmem := he ▸ List.getElem_mem hi
  have hj := index_lt (show some (x,true) ∈ trace a from hmem)
  have hj' : index (trace a) (some (x,true)) < a.length := by simpa [trace] using hj
  have he' := (red_symbol (x := x) hj').mp (by simpa only [trace,List.getElem_map] using index_val hmem)
  have hu := List.idxOf_getElem hn _ hj'
  have hv := List.idxOf_getElem hn i hs
  rw [he'] at hu
  rw [hh] at hv
  exact hu.symm.trans hv

theorem trace_card {F : Finset (Finset V)} {k : ℕ} (hk : ∀ X ∈ F, X.card = k)
    (hk' : 0 < k) (C : Finset V) : (traces F C).card ≤ k ^ C.card := by
  classical
  let code (t : List (Option (V × Bool))) (x : C) : Fin k :=
    ⟨index t (some (x.val,true)) % k, Nat.mod_lt _ hk'⟩
  have law (t : List (Option (V × Bool))) (ht : t ∈ traces F C) :
      t.length = k ∧
      (∀ x : C, (code t x).val = index t (some (x.val,true)) ∧ some (x.val,true) ∈ t) ∧
      (∀ i (hi : i < t.length), t[i] ≠ none →
        ∃ x : C, t[i] = some (x.val,true) ∧ (code t x).val = i) := by
    obtain ⟨X,hX,hh⟩ := mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    have hn := (mem_orders.mp ha).nodup_iff.mpr (nodup_toList _)
    have hlen : (trace a).length = k := by
      rw [trace,List.length_map,(mem_orders.mp ha).length_eq,length_toList,marked_size,
        hk X (mem_filter.mp hX).1]
    refine ⟨hlen,?_,?_⟩
    · intro x
      have hx : (x.val,true) ∈ a := by
        rw [← List.mem_toFinset,orders_set ha]
        exact mem_image.mpr ⟨x.val,(mem_filter.mp hX).2 x.property,by simp [label,x.property]⟩
      have ht' : some (x.val,true) ∈ trace a :=
        List.mem_map.mpr ⟨_,hx,by simp [symbol,isRed]⟩
      exact ⟨Nat.mod_eq_of_lt ((index_lt ht').trans_eq hlen),ht'⟩
    · intro i hi ht'
      have hia : i < a.length := by simpa [trace] using hi
      have hr : isRed a[i] := by
        apply Classical.byContradiction
        intro hbad
        exact ht' (by simp only [trace,List.getElem_map,symbol,if_neg hbad])
      have hm : a[i] ∈ (marked C X).filter isRed :=
        mem_filter.mpr ⟨by rw [← orders_set ha]; exact List.mem_toFinset.mpr (List.getElem_mem hia),hr⟩
      rw [recover_red (mem_filter.mp hX).2] at hm
      obtain ⟨x,hx,he⟩ := mem_image.mp hm
      have ha' : (trace a)[i] = some (x,true) := by
        simp only [trace,List.getElem_map]
        exact (red_symbol hia).mpr (by rw [← he]; simp [label,hx])
      exact ⟨⟨x,hx⟩,ha',by
        change index (trace a) (some (x,true)) % k = i
        rw [red_position hn hi ha', Nat.mod_eq_of_lt (hi.trans_eq hlen)]⟩
  have aux (t u : List (Option (V × Bool))) (ht : t ∈ traces F C) (hu : u ∈ traces F C)
      (h : code t = code u) (i : ℕ) (hi : i < t.length) (hj : i < u.length)
      (he : t[i] ≠ none) : t[i] = u[i] := by
    obtain ⟨x,hx,hix⟩ := (law t ht).2.2 i hi he
    obtain ⟨he',hm⟩ := (law u hu).2.1 x
    rw [h,he'] at hix
    rw [hx]
    have hh := index_val hm
    simpa only [hix] using hh.symm
  have hcard := card_le_card_of_injOn (s := traces F C) (t := univ) code
    (fun _ _ => mem_univ _) (by
      intro t ht u hu h
      apply List.ext_getElem ((law t ht).1.trans (law u hu).1.symm)
      intro i hi hj
      by_cases he : t[i] = none
      · by_cases he' : u[i] = none
        · exact he.trans he'.symm
        · exact (aux u t hu ht h.symm i hj hi he').symm
      · exact aux t u ht hu h i hi hj he)
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hcard

end
end RandomGrid.Tagged
