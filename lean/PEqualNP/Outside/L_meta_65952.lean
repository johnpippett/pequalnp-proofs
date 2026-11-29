import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65952

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426979 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65952

theorem PEqualNP.Outside.L_meta_65952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426979 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65952.witness, PEqualNP.Outside.L_meta_65952.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65952.witness_represents⟩
