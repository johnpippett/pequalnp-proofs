import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65418

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.and, [17, 21]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20326695 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65418

theorem PEqualNP.Outside.L_meta_65418 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20326695 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65418.witness, PEqualNP.Outside.L_meta_65418.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65418.witness_represents⟩
