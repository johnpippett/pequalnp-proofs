import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64868

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [16, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331811 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64868

theorem PEqualNP.Outside.L_meta_64868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331811 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64868.witness, PEqualNP.Outside.L_meta_64868.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64868.witness_represents⟩
