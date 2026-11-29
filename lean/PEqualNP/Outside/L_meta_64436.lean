import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64436

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [18, 5]⟩, ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.and, [1, 3]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230498 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64436

theorem PEqualNP.Outside.L_meta_64436 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230498 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64436.witness, PEqualNP.Outside.L_meta_64436.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64436.witness_represents⟩
