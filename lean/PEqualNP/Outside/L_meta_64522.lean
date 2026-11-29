import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64522

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [13, 20]⟩, ⟨GateOp.and, [21, 18]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291875 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64522

theorem PEqualNP.Outside.L_meta_64522 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291875 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64522.witness, PEqualNP.Outside.L_meta_64522.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64522.witness_represents⟩
