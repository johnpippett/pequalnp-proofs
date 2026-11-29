import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65542

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 21]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358374 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65542

theorem PEqualNP.Outside.L_meta_65542 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358374 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65542.witness, PEqualNP.Outside.L_meta_65542.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65542.witness_represents⟩
