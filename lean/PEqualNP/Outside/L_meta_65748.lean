import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65748

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 19]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395139 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65748

theorem PEqualNP.Outside.L_meta_65748 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395139 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65748.witness, PEqualNP.Outside.L_meta_65748.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65748.witness_represents⟩
