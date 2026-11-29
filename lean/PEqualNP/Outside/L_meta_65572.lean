import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65572

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359398 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65572

theorem PEqualNP.Outside.L_meta_65572 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359398 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65572.witness, PEqualNP.Outside.L_meta_65572.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65572.witness_represents⟩
