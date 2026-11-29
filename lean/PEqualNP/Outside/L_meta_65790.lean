import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65790

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395426 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65790

theorem PEqualNP.Outside.L_meta_65790 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395426 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65790.witness, PEqualNP.Outside.L_meta_65790.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65790.witness_represents⟩
