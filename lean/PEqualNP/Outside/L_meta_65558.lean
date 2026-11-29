import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65558

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359365 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65558

theorem PEqualNP.Outside.L_meta_65558 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359365 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65558.witness, PEqualNP.Outside.L_meta_65558.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65558.witness_represents⟩
