import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64440

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [22, 15]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230500 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64440

theorem PEqualNP.Outside.L_meta_64440 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230500 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64440.witness, PEqualNP.Outside.L_meta_64440.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64440.witness_represents⟩
