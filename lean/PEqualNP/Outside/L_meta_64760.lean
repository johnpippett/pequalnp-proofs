import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64760

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.and, [18, 12]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.and, [20, 13]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325667 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64760

theorem PEqualNP.Outside.L_meta_64760 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325667 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64760.witness, PEqualNP.Outside.L_meta_64760.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64760.witness_represents⟩
