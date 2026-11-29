import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64548

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [17, 2]⟩, ⟨GateOp.and, [18, 10]⟩, ⟨GateOp.or, [19, 16]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292999 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64548

theorem PEqualNP.Outside.L_meta_64548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292999 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64548.witness, PEqualNP.Outside.L_meta_64548.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64548.witness_represents⟩
